package eu.kanade.tachiyomi.multisrc.kemono

import android.content.Context
import android.os.Handler
import android.os.Looper
import android.os.SystemClock
import android.util.LruCache
import android.widget.Toast
import androidx.preference.ListPreference
import androidx.preference.Preference
import androidx.preference.PreferenceScreen
import androidx.preference.SwitchPreferenceCompat
import eu.kanade.tachiyomi.multisrc.kemono.KemonoCreatorDto.Companion.serviceName
import eu.kanade.tachiyomi.multisrc.kemono.rar.CancelSignal
import eu.kanade.tachiyomi.multisrc.kemono.rar.OkHttpRangeSeeker
import eu.kanade.tachiyomi.multisrc.kemono.rar.RarEntry
import eu.kanade.tachiyomi.multisrc.kemono.rar.extractEntry
import eu.kanade.tachiyomi.multisrc.kemono.rar.indexRemoteRar
import eu.kanade.tachiyomi.network.HttpException
import eu.kanade.tachiyomi.source.ConfigurableSource
import eu.kanade.tachiyomi.source.model.FilterList
import keiyoushi.network.Fetch
import keiyoushi.network.get
import keiyoushi.source.KeiSource
import keiyoushi.source.model.MangasPage
import keiyoushi.source.model.Page
import keiyoushi.source.model.SChapter
import keiyoushi.source.model.SManga
import keiyoushi.source.model.SMangaUpdate
import keiyoushi.utils.applicationContext
import keiyoushi.utils.firstInstanceOrNull
import keiyoushi.utils.getIntOrNull
import keiyoushi.utils.getPreferences
import keiyoushi.utils.parseAs
import keiyoushi.utils.stringOrNull
import keiyoushi.utils.toJsonString
import keiyoushi.zip.dataRange
import keiyoushi.zip.range
import keiyoushi.zip.rangeSource
import keiyoushi.zip.readEntry
import keiyoushi.zip.zipDirectory
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.async
import kotlinx.coroutines.awaitAll
import kotlinx.coroutines.coroutineScope
import kotlinx.coroutines.delay
import kotlinx.coroutines.withContext
import kotlinx.coroutines.withTimeoutOrNull
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import okhttp3.Cache
import okhttp3.CacheControl
import okhttp3.Dispatcher
import okhttp3.HttpUrl
import okhttp3.HttpUrl.Companion.toHttpUrl
import okhttp3.Interceptor
import okhttp3.MediaType.Companion.toMediaType
import okhttp3.OkHttpClient
import okhttp3.Protocol
import okhttp3.Request
import okhttp3.Response
import okhttp3.ResponseBody
import okhttp3.ResponseBody.Companion.asResponseBody
import okio.buffer
import java.io.File
import java.io.IOException
import java.util.concurrent.ConcurrentHashMap
import kotlin.time.Duration.Companion.minutes
import kotlin.time.Duration.Companion.seconds

abstract class Kemono :
    KeiSource(),
    ConfigurableSource {
    open val getTypes: List<String> = emptyList()

    private val preferences = getPreferences()
    private val baseApiUrl get() = "$baseUrl/api/v1"
    private val imgUrl get() = baseUrl.replace("//", "//img.")
    protected open val iconsOnImgHost = true
    private val iconUrl get() = if (iconsOnImgHost) imgUrl else baseUrl
    private val hasFancards get() = "Pixiv Fanbox" in getTypes
    private val currentType get() = preferences.getString(INCLUDE_TYPE, "auto") ?: "auto"
    private val datePref get() = preferences.getString(POST_DATE_PREF, POST_DATE_PUBLISHED)!!
    private val rarIndexCache = LruCache<String, IndexedRar>(20)
    private val rarIndexLocks = ConcurrentHashMap<String, Any>()

    @Volatile
    private var fileServersUnreachable = false
    private val hostPacers = ConcurrentHashMap<String, HostPacer>()

    override fun OkHttpClient.Builder.configureClient() = apply {
        // Isolate from the app's shared Dispatcher so concurrent source downloads and DoH aren't
        // starved, and raise maxRequestsPerHost to match Mihon/Komikku's 1..15 page concurrency.
        dispatcher(
            Dispatcher().apply {
                maxRequests = 64
                maxRequestsPerHost = 15
            },
        )
        addInterceptor(::zipInterceptor)
        addInterceptor(::rarInterceptor)
        addInterceptor(::apiAcceptInterceptor)
        addInterceptor(::thumbnailInterceptor)
        addInterceptor(::adaptiveRateLimitInterceptor)
        cache(
            Cache(
                directory = File(
                    applicationContext.externalCacheDir ?: applicationContext.cacheDir,
                    "network_cache_${name.lowercase()}",
                ),
                maxSize = 50L * 1024 * 1024, // 50 MiB
            ),
        )
        // Keep pooled HTTP/2 connections alive and detect dead sockets quickly during long downloads
        pingInterval(20.seconds)
        readTimeout(5.minutes)
    }

    private fun apiAcceptInterceptor(chain: Interceptor.Chain): Response {
        val req = chain.request()
        return if (req.url.pathSegments.firstOrNull() == "api") {
            chain.proceed(req.newBuilder().header("Accept", "text/css").build())
        } else {
            chain.proceed(req)
        }
    }

    // Self-tuning per-host pacer: starts unthrottled, measures the host's actual sustainable
    // interval when recovering from a 429, and slowly eases back toward full speed on successes.
    private class HostPacer {
        private var intervalMs = 0L
        private var lastDispatchMs = 0L
        private var cooldownUntilMs = 0L
        private var backingOff = false
        private var windowStartMs = 0L
        private var lastSuccessMs = 0L
        private var windowSuccesses = 0

        fun waitForTurn(chain: Interceptor.Chain) {
            while (true) {
                if (chain.call().isCanceled()) throw IOException("Canceled")
                val waitMs = synchronized(this) {
                    val now = SystemClock.elapsedRealtime()
                    val readyAt = maxOf(
                        if (intervalMs > 0L) lastDispatchMs + intervalMs else 0L,
                        cooldownUntilMs,
                    )
                    if (now >= readyAt) {
                        lastDispatchMs = now
                        0L
                    } else {
                        readyAt - now
                    }
                }
                if (waitMs <= 0L) return
                try {
                    Thread.sleep(minOf(waitMs, 250L))
                } catch (e: InterruptedException) {
                    Thread.currentThread().interrupt()
                    throw IOException("Canceled", e)
                }
            }
        }

        fun onSuccess() = synchronized(this) {
            val now = SystemClock.elapsedRealtime()
            if (now < cooldownUntilMs) return@synchronized
            if (backingOff) {
                backingOff = false
                if (windowSuccesses > 0) {
                    val measured = (now - windowStartMs) / windowSuccesses
                    intervalMs = maxOf(measured, intervalMs).coerceIn(100L, MAX_INTERVAL_MS)
                }
                windowStartMs = now
                windowSuccesses = 1
            } else {
                if (windowSuccesses == 0 || now - lastSuccessMs > IDLE_RESET_MS) {
                    windowStartMs = now
                    windowSuccesses = 0
                }
                windowSuccesses++
                if (intervalMs > 0L) {
                    intervalMs = (intervalMs - 20L).coerceAtLeast(0L)
                }
            }
            lastSuccessMs = now
        }

        fun onRateLimited(retryAfterMs: Long) = synchronized(this) {
            val now = SystemClock.elapsedRealtime()
            if (!backingOff) {
                backingOff = true
                intervalMs = if (intervalMs == 0L) 500L else (intervalMs * 5 / 4).coerceAtMost(MAX_INTERVAL_MS)
            }
            cooldownUntilMs = maxOf(cooldownUntilMs, now + retryAfterMs)
        }
    }

    private fun adaptiveRateLimitInterceptor(chain: Interceptor.Chain): Response {
        val request = chain.request()
        // Separate /api/ from /icons/ on the main host so cover loading never delays API calls
        val key = if (request.url.pathSegments.firstOrNull() == "api") {
            "${request.url.host}/api"
        } else {
            request.url.host
        }
        val pacer = hostPacers.computeIfAbsent(key) { HostPacer() }

        for (attempt in 0..MAX_429_RETRIES) {
            pacer.waitForTurn(chain)
            val response = chain.proceed(request)
            if (response.code == 429 && attempt < MAX_429_RETRIES) {
                val retryAfterMs = (
                    response.header("Retry-After")?.toLongOrNull()?.times(1000L)
                        ?: ((2L shl attempt) * 1000L)
                    ).coerceIn(1000L, 30_000L)
                response.close()
                pacer.onRateLimited(retryAfterMs)
                continue
            }
            if (response.isSuccessful) pacer.onSuccess()
            return response
        }
        throw IOException("Rate limit retries exhausted")
    }

    private fun thumbnailInterceptor(chain: Interceptor.Chain): Response {
        val request = chain.request()
        val fallbackUrl = request.url.toThumbnailUrl()
            ?: return chain.proceed(request)

        // Some images in post text have no thumbnail
        if (preferences.getBoolean(USE_LOW_RES_IMG, false)) {
            val thumbnailResponse = chain.proceed(request.newBuilder().url(fallbackUrl).build())
            if (thumbnailResponse.isSuccessful || thumbnailResponse.code == 429) return thumbnailResponse
            thumbnailResponse.close()
            return chain.proceed(request)
        }

        if (!preferences.getBoolean(FALLBACK_LOW_RES_IMG, true)) {
            return chain.proceed(request)
        }

        // Skip nX file servers once unreachable for the session; tX temp_url servers are distinct
        val isFileServer = request.url.pathSegments.firstOrNull() == "data"
        var failedWithIo = false
        if (!isFileServer || !fileServersUnreachable) {
            try {
                val response = chain.proceed(request)
                if (response.isSuccessful || response.code == 429) return response
                response.close()
            } catch (e: IOException) {
                if (chain.call().isCanceled()) throw e
                failedWithIo = true
            }
        }

        val fallbackResponse = chain.proceed(request.newBuilder().url(fallbackUrl).build())
        if (isFileServer && failedWithIo && fallbackResponse.isSuccessful) {
            fileServersUnreachable = true
        }
        if (isFileServer && (failedWithIo || fileServersUnreachable) && fallbackResponse.code == 404) {
            fallbackResponse.close()
            throw IOException("Image server unreachable, try another network")
        }
        return fallbackResponse
    }

    private fun HttpUrl.toThumbnailUrl(): HttpUrl? = when {
        pathSegments.firstOrNull() == "data" && encodedPath.isImageFile() ->
            "$imgUrl/thumbnail$encodedPath".toHttpUrl()
        pathSegments.firstOrNull() == "f" && fragment?.isImageFile() == true ->
            "$imgUrl/thumbnail/data$fragment".toHttpUrl()
        else -> null
    }

    override suspend fun getPopularMangaList(page: Int): MangasPage = getSearchMangaList(page, "", getFilterList(null))

    override suspend fun getLatestMangaList(page: Int): MangasPage = getSearchMangaList(page, "", getLatestUpdatesFilterList(getTypes))

    override suspend fun getSearchMangaList(page: Int, query: String, filters: FilterList): MangasPage {
        val isPostsMode = filters.firstInstanceOrNull<SearchModeFilter>()?.isPostsMode == true
        val typeFilter = filters.firstInstanceOrNull<TypeFilter>()
        val typeIncluded = typeFilter?.state?.filter { it.isIncluded() }?.mapTo(HashSet()) { it.value }.orEmpty()
        val typeExcluded = typeFilter?.state?.filter { it.isExcluded() }?.mapTo(HashSet()) { it.value }.orEmpty()

        val fav = when (filters.firstInstanceOrNull<FavoritesFilter>()?.state?.firstOrNull()?.state) {
            1 -> true
            2 -> false
            else -> null
        }

        val trimmedQuery = query.trim()
        return if (isPostsMode) {
            searchPosts(page, trimmedQuery, typeIncluded, typeExcluded, fav)
        } else {
            searchCreators(page, trimmedQuery, filters, typeIncluded, typeExcluded, fav)
        }
    }

    private suspend fun searchCreators(
        page: Int,
        query: String,
        filters: FilterList,
        typeIncluded: Set<String>,
        typeExcluded: Set<String>,
        fav: Boolean?,
    ): MangasPage {
        val sortFilter = filters.firstInstanceOrNull<SortFilter>()
        val sort = sortFilter?.let {
            it.getValue() to if (it.state!!.ascending) "asc" else "desc"
        } ?: ("pop" to "desc")

        val (allCreators, favoritesMap) = coroutineScope {
            val favDeferred = if (fav != null) {
                async { fetchFavorites<KemonoFavoritesDto>("artist").associate { (it.service to it.id) to it.favedSeq } }
            } else {
                null
            }
            val cacheControl = CacheControl.Builder().maxStale(30.minutes).build()
            val creators = client.get("$baseApiUrl/creators", Fetch.XHR, cacheControl).parseAs<List<KemonoCreatorDto>>()
            creators to favDeferred?.await().orEmpty()
        }

        val filtered = allCreators.filter { creator ->
            if (creator.service.equals(DISCORD, ignoreCase = true)) return@filter false
            val matchesFav = fav == null || ((creator.service to creator.id) in favoritesMap) == fav
            val matchesQuery = query.isEmpty() ||
                creator.name.contains(query, ignoreCase = true) ||
                creator.publicId?.contains(query, ignoreCase = true) == true ||
                creator.id == query
            matchesType(creator.service, typeIncluded, typeExcluded) && matchesFav && matchesQuery
        }

        val comparator: Comparator<KemonoCreatorDto> = when (sort.first) {
            "pop" -> compareBy { it.favorited }
            "tit" -> compareBy(String.CASE_INSENSITIVE_ORDER) { it.name }
            "serv" -> compareBy { it.service }
            "new" -> compareBy { it.indexedDate }
            "fav" -> {
                if (fav != true) throw Exception("Please check 'Favorites Only' Filter")
                compareBy { favoritesMap[it.service to it.id] ?: 0L }
            }
            else -> compareBy { it.updatedDate }
        }
        val sorted = filtered.sortedWith(if (sort.second == "desc") comparator.reversed() else comparator)
        return paginate(sorted, page, PAGE_CREATORS_LIMIT) { it.toSManga(iconUrl) }
    }

    private suspend fun searchPosts(
        page: Int,
        query: String,
        typeIncluded: Set<String>,
        typeExcluded: Set<String>,
        fav: Boolean?,
    ): MangasPage {
        val pref = datePref
        val includeImages = currentType != "archives"
        val includeArchives = currentType != "images"

        fun KemonoPostDto.isListed(): Boolean = matchesType(service, typeIncluded, typeExcluded) && hasContent(includeImages, includeArchives)

        if (fav == true) {
            val favorites = fetchFavorites<KemonoPostDto>("post")
                .filter { it.isListed() && it.matches(query) }
                .sortedByDescending { it.favedSeq }
            return paginate(favorites, page, PAGE_POST_LIMIT) {
                it.toSManga(creator = null, baseUrl = baseUrl, imgUrl = imgUrl, iconUrl = iconUrl, datePref = pref)
            }
        }

        val url = baseApiUrl.toHttpUrl().newBuilder().apply {
            addPathSegment("posts")
            addQueryParameter("o", ((page - 1) * PAGE_POST_LIMIT).toString())
            if (query.isNotEmpty()) addQueryParameter("q", query)
        }.build()

        val (posts, favorited) = coroutineScope {
            val favDeferred = if (fav == false) {
                async { fetchFavorites<KemonoPostDto>("post").mapTo(HashSet()) { it.postPath } }
            } else {
                null
            }
            val fetched = client.get(url, Fetch.XHR).parseAs<JsonElement>()
                .let { (it as? JsonObject)?.get("posts") ?: it }
                .parseAs<List<KemonoPostDto>>()
            fetched to favDeferred?.await().orEmpty()
        }

        val mangas = posts
            .filter { it.isListed() && it.postPath !in favorited }
            .map { it.toSManga(creator = null, baseUrl = baseUrl, imgUrl = imgUrl, iconUrl = iconUrl, datePref = pref) }
        return MangasPage(mangas, posts.size == PAGE_POST_LIMIT)
    }

    private fun matchesType(service: String, included: Set<String>, excluded: Set<String>): Boolean {
        val sName = service.serviceName().lowercase()
        return (included.isEmpty() || sName in included) && sName !in excluded
    }

    private inline fun <T> paginate(items: List<T>, page: Int, limit: Int, transform: (T) -> SManga): MangasPage {
        val start = (page - 1) * limit
        if (start >= items.size) return MangasPage(emptyList(), false)
        val end = minOf(start + limit, items.size)
        return MangasPage(items.subList(start, end).map(transform), end < items.size)
    }

    private suspend inline fun <reified T> fetchFavorites(type: String): List<T> = client.get("$baseApiUrl/account/favorites?type=$type", Fetch.XHR, ensureSuccess = false).use { resp ->
        if (resp.code == 401) throw Exception("Log in via WebView to use Favorites")
        if (!resp.isSuccessful) throw HttpException(resp.code)
        resp.parseAs()
    }

    override suspend fun getMangaByUrl(url: HttpUrl): SManga? {
        if (url.host != baseUrl.toHttpUrl().host) return null
        val segments = url.pathSegments.filter(String::isNotEmpty)
        if (segments.size < 3 || segments[0] == DISCORD || segments[1] != "user") return null
        val (service, _, user) = segments
        return when (segments.size) {
            3 -> fetchCreatorOrNull(service, user)?.toSManga(iconUrl)
            5 if segments[3] == "post" -> coroutineScope {
                val creatorDeferred = async { fetchCreatorOrNull(service, user) }
                val post = fetchPostOrNull("/$service/user/$user/post/${segments[4]}") ?: return@coroutineScope null
                post.toSManga(creatorDeferred.await()?.name, baseUrl, imgUrl, iconUrl, datePref).apply {
                    initialized = true
                }
            }
            else -> null
        }
    }

    override val supportsRelatedMangas = true

    override suspend fun getRelatedMangaList(manga: SManga): List<SManga> {
        val segments = getMangaUrl(manga).toHttpUrl().pathSegments.filter(String::isNotEmpty)
        if (segments.size < 3 || segments[1] != "user") return emptyList()
        val (service, _, user) = segments
        return coroutineScope {
            val linksDeferred = async { fetchLinks(service, user) }
            val creator = if (segments.size == 5 && segments[3] == "post") fetchCreatorOrNull(service, user) else null
            (listOfNotNull(creator) + linksDeferred.await())
                .distinctBy { it.service to it.id }
                .map { it.toSManga(iconUrl) }
        }
    }

    override suspend fun getMangaUpdate(
        manga: SManga,
        chapters: List<SChapter>,
        fetchDetails: Boolean,
        fetchChapters: Boolean,
    ): SMangaUpdate {
        val segments = getMangaUrl(manga).toHttpUrl().pathSegments.filter(String::isNotEmpty)
        val (service, _, user) = segments
        val pref = datePref
        val includeImages = currentType != "archives"
        val includeArchives = currentType != "images"

        if (segments.size == 5 && segments[3] == "post") {
            val post = fetchPost(manga.url)
            return SMangaUpdate(
                manga = {
                    if (fetchDetails) {
                        post.toSManga(fetchCreatorOrNull(service, user)?.name ?: manga.author, baseUrl, imgUrl, iconUrl, pref)
                    } else {
                        manga
                    }
                },
                chapters = {
                    if (fetchChapters) {
                        if (post.hasContent(includeImages, includeArchives)) {
                            listOf(
                                post.toSChapter(pref).apply {
                                    name = "Post"
                                    chapterNumber = 1f
                                },
                            )
                        } else {
                            emptyList()
                        }
                    } else {
                        chapters
                    }
                },
            )
        }

        return coroutineScope {
            val detailsDeferred = if (fetchDetails) async { fetchCreatorDetails(manga, service, user) } else null
            val chaptersDeferred = if (fetchChapters) {
                async { fetchChapterList(manga, service, user, chapters, pref, includeImages, includeArchives) }
            } else {
                null
            }
            val chapterResult = chaptersDeferred?.await()
            val updatedManga = (detailsDeferred?.await() ?: manga).apply {
                if (chapterResult?.fetchedPages != null) {
                    memo = JsonObject(
                        memo + mapOf(
                            FETCHED_PAGES_MEMO to JsonPrimitive(chapterResult.fetchedPages),
                            FETCHED_DATE_MEMO to JsonPrimitive(pref),
                            FETCHED_VERSION_MEMO to JsonPrimitive(CHAPTER_LIST_VERSION),
                            FETCHED_IMAGES_MEMO to JsonPrimitive(if (includeImages) 1 else 0),
                            FETCHED_ARCHIVES_MEMO to JsonPrimitive(if (includeArchives) 1 else 0),
                        ),
                    )
                }
            }
            SMangaUpdate(updatedManga, chapterResult?.chapters ?: chapters)
        }
    }

    private suspend fun fetchCreatorDetails(manga: SManga, service: String, user: String): SManga = coroutineScope {
        val profileDeferred = async { fetchCreatorOrNull(service, user) }
        val tagsDeferred = async { fetchOptionalList<KemonoTagDto>("$baseApiUrl/$service/user/$user/tags") }
        val announcementsDeferred = async { fetchOptionalList<KemonoAnnouncementDto>("$baseApiUrl/$service/user/$user/announcements") }
        val linksDeferred = async { fetchLinks(service, user) }

        val creator = profileDeferred.await() ?: return@coroutineScope manga
        creator.toDetailedSManga(
            baseUrl = baseUrl,
            iconUrl = iconUrl,
            tags = tagsDeferred.await(),
            announcements = announcementsDeferred.await(),
            links = linksDeferred.await(),
        ).apply {
            memo = manga.memo
        }
    }

    private class ChapterListResult(val chapters: List<SChapter>, val fetchedPages: Int?)

    private suspend fun fetchChapterList(
        manga: SManga,
        service: String,
        user: String,
        chapters: List<SChapter>,
        datePref: String,
        includeImages: Boolean,
        includeArchives: Boolean,
    ): ChapterListResult = coroutineScope {
        val pages = preferences.getString(POST_PAGES_PREF, POST_PAGES_DEFAULT)?.toIntOrNull()?.coerceIn(1, POST_PAGES_MAX)
            ?: POST_PAGES_DEFAULT.toInt()
        val showFancards = service == "fanbox" && hasFancards && preferences.getBoolean(SHOW_FANCARDS_PREF, false)
        val postChapters = chapters.filterNot { it.url.endsWith("/fancards") }
        val fetchedPages = manga.memo.getIntOrNull(FETCHED_PAGES_MEMO) ?: 0
        val fetchedDatePref = manga.memo[FETCHED_DATE_MEMO]?.stringOrNull
        val fetchedVersion = manga.memo.getIntOrNull(FETCHED_VERSION_MEMO)
        val fetchedImages = manga.memo.getIntOrNull(FETCHED_IMAGES_MEMO)?.let { it == 1 }
        val fetchedArchives = manga.memo.getIntOrNull(FETCHED_ARCHIVES_MEMO)?.let { it == 1 }

        val dateChanged = fetchedDatePref != null && fetchedDatePref != datePref
        val versionChanged = fetchedVersion != CHAPTER_LIST_VERSION
        val contentChanged = (fetchedImages != null && fetchedImages != includeImages) ||
            (fetchedArchives != null && fetchedArchives != includeArchives)

        // Once the configured pages are loaded for the current settings, subsequent updates
        // only fetch posts newer than the newest known one; changing settings reloads its pages.
        val newOnly = fetchedPages == pages &&
            fetchedDatePref == datePref &&
            !versionChanged &&
            !contentChanged &&
            postChapters.isNotEmpty()
        val known = postChapters.mapTo(HashSet()) { it.url }

        val fancardsDeferred = if (showFancards) async { fetchFancardsChapter(user) } else null
        var offset = 0
        var hasNextPage = true
        val newPosts = ArrayList<SChapter>()
        val maxPages = if (newOnly) POST_PAGES_MAX else pages
        var hitKnown = false

        while (hasNextPage && offset < maxPages * PAGE_POST_LIMIT) {
            val page: List<KemonoPostDto> = retry("$baseApiUrl${manga.url}/posts?o=$offset").parseAs()
            for (post in page) {
                val chapter = post.toSChapter(datePref)
                if (newOnly && chapter.url in known) {
                    hitKnown = true
                    break
                }
                if (post.hasContent(includeImages, includeArchives)) {
                    newPosts.add(chapter)
                }
            }
            if (hitKnown) break
            offset += PAGE_POST_LIMIT
            hasNextPage = page.size == PAGE_POST_LIMIT
        }

        val combinedPosts = when {
            hitKnown -> newPosts + postChapters
            dateChanged || contentChanged || versionChanged -> newPosts
            else -> {
                val loaded = newPosts.mapTo(HashSet()) { it.url }
                newPosts + postChapters.filter { it.url !in loaded }
            }
        }

        val fancardsChapter = fancardsDeferred?.await()
        val finalChapters = if (fancardsChapter != null) {
            combinedPosts + fancardsChapter
        } else {
            combinedPosts
        }

        // Unique numbers stop "Skip duplicate chapters" merging posts
        finalChapters.forEachIndexed { index, chapter ->
            chapter.chapterNumber = (finalChapters.size - index).toFloat()
        }

        val needsMemoUpdate = !newOnly || fetchedDatePref == null || fetchedImages == null || fetchedArchives == null
        ChapterListResult(finalChapters, if (needsMemoUpdate) pages else null)
    }

    private suspend fun fetchFancardsChapter(user: String): SChapter? {
        val fancards = fetchOptionalList<KemonoFancardDto>("$baseApiUrl/fanbox/user/$user/fancards")
            .filter { it.isValidImage }
        if (fancards.isEmpty()) return null

        return SChapter(
            url = "/fanbox/user/$user/fancards",
            name = "Fancards",
            dateUpload = fancards.maxOf { it.addedDate },
        )
    }

    private suspend fun <T> getOrNull404(url: String, parse: (Response) -> T): T? = client.get(url, Fetch.XHR, ensureSuccess = false).use { resp ->
        if (resp.code == 404) return null
        if (!resp.isSuccessful) throw HttpException(resp.code)
        parse(resp)
    }

    private suspend fun fetchCreatorOrNull(service: String, user: String): KemonoCreatorDto? = getOrNull404("$baseApiUrl/$service/user/$user/profile") { it.parseAs() }

    private suspend fun fetchPost(path: String): KemonoPostDto = client.get("$baseApiUrl$path", Fetch.XHR).parseAs<JsonObject>().toPost()

    private suspend fun fetchPostOrNull(path: String): KemonoPostDto? = getOrNull404("$baseApiUrl$path") { it.parseAs<JsonObject>().toPost() }

    // Kemono and Coomer wrap the post and list file servers next to it; Pawchive returns the post itself
    private fun JsonObject.toPost(): KemonoPostDto {
        if ("post" !in this) return parseAs()
        val response = parseAs<KemonoPostResponseDto>()
        return response.post.apply { fillServers(response.servers) }
    }

    private suspend fun fetchLinks(service: String, user: String): List<KemonoCreatorDto> = fetchOptionalList<KemonoCreatorDto>("$baseApiUrl/$service/user/$user/links")
        .filter { it.service != DISCORD }

    private suspend inline fun <reified T> fetchOptionalList(url: String): List<T> = client.get(url, Fetch.XHR, ensureSuccess = false).use { if (it.isSuccessful) it.parseAs() else emptyList() }

    private suspend fun retry(url: String): Response {
        var code = 0
        repeat(3) { attempt ->
            val response = client.get(url, Fetch.XHR, ensureSuccess = false)
            if (response.isSuccessful) return response
            code = response.code
            response.close()
            if (code !in 500..599) throw HttpException(code)
            if (attempt < 2) delay((1L shl attempt).seconds)
        }
        throw HttpException(code)
    }

    private fun alert(message: String) {
        Handler(Looper.getMainLooper()).post { Toast.makeText(applicationContext, message, Toast.LENGTH_SHORT).show() }
    }

    override suspend fun getPageList(chapter: SChapter): List<Page> {
        val url = "$baseApiUrl${chapter.url}"
        if (chapter.url.endsWith("/fancards")) {
            return client.get(url, Fetch.XHR).parseAs<List<KemonoFancardDto>>()
                .filter { it.isValidImage }
                .mapIndexed { i, f -> Page(i, imageUrl = f.thumbnailUrl(imgUrl)) }
        }

        val postData = fetchPost(chapter.url)
        val fallback = preferences.getBoolean(FALLBACK_LOW_RES_IMG, true)
        // Post text comes before files on the site
        val imageUrls = postData.contentImageUrls(baseUrl) +
            postData.images.map { it.imageUrl(imgUrl, postData.hasFull, false) }
        val previewUrls = postData.previews.map { it.imageUrl(imgUrl, postData.hasFull, fallback) }
        val hasArchives = postData.archives.any { it.dataUrl != null }

        return when (currentType) {
            "auto" -> if (imageUrls.isEmpty()) {
                fetchArchiveImageUrls(postData).ifEmpty {
                    if (hasArchives) alert("Couldn't load archive, trying previews")
                    previewUrls
                }
            } else {
                withTimeoutOrNull(6.seconds) { fetchArchiveImageUrls(postData) }?.takeIf { it.size > imageUrls.size } ?: imageUrls
            }
            "auto_image" -> imageUrls.ifEmpty {
                if (!hasArchives) return@ifEmpty previewUrls
                alert("No full images found, trying archive")
                fetchArchiveImageUrls(postData).ifEmpty {
                    alert("Couldn't load archive, trying previews")
                    previewUrls
                }
            }
            "auto_archive" -> fetchArchiveImageUrls(postData).ifEmpty {
                if (hasArchives) alert("Couldn't load archive, trying post images")
                imageUrls.ifEmpty { previewUrls }
            }
            "images" -> imageUrls + previewUrls
            "archives" -> fetchArchiveImageUrls(postData)
            else -> imageUrls + previewUrls + fetchArchiveImageUrls(postData)
        }.mapIndexed { i, imageUrl -> Page(i, imageUrl = imageUrl) }
    }

    private suspend fun fetchArchiveImageUrls(post: KemonoPostDto): List<String> = coroutineScope {
        post.archives.filter { it.dataUrl != null }.map {
            async {
                when (it.name?.takeIf(String::isArchive)?.ext() ?: it.path.ext()) {
                    "zip", "cbz", "epub" -> fetchZipImageUrls(it)
                    "rar", "cbr" -> fetchRarImageUrls(it)
                    else -> emptyList()
                }
            }
        }.awaitAll().flatten()
    }

    private class IndexedRar(
        val resolvedUrl: String,
        val imageEntries: List<RarEntry>,
        val byHeaderPos: Map<Long, RarEntry>,
    )

    private fun getOrIndexRar(archiveUrl: String, cancelSignal: CancelSignal, forceRefresh: Boolean = false): IndexedRar {
        if (!forceRefresh) rarIndexCache.get(archiveUrl)?.let { return it }
        val lock = rarIndexLocks.computeIfAbsent(archiveUrl) { Any() }
        synchronized(lock) {
            if (!forceRefresh) rarIndexCache.get(archiveUrl)?.let { return it }
            return try {
                val seeker = OkHttpRangeSeeker.create(archiveUrl, client, headers, readAheadBytes = 2 * 1024, cancelSignal = cancelSignal)
                val imageEntries = seeker.use { s ->
                    indexRemoteRar(s)
                        .filter { !it.isDir && !it.isRedir }
                        .sortedRenderableImages { it.filename }
                }
                IndexedRar(
                    resolvedUrl = seeker.url,
                    imageEntries = imageEntries,
                    byHeaderPos = imageEntries.associateBy { it.headerPos },
                ).also { rarIndexCache.put(archiveUrl, it) }
            } finally {
                rarIndexLocks.remove(archiveUrl, lock)
            }
        }
    }

    private inline fun <T> List<T>.sortedRenderableImages(crossinline nameOf: (T) -> String): List<T> = filter { isRenderableImageName(nameOf(it)) }
        .sortedWith(compareBy(naturalComparator(true), nameOf))

    private fun createUrl(type: String, vararg params: Pair<String, Any?>, fragment: String? = null): String = HttpUrl.Builder().scheme("https").host(LOCAL_HOST).addPathSegment(type).apply {
        params.forEach { (k, v) -> if (v != null) addQueryParameter(k, v.toString()) }
        if (fragment != null) fragment(fragment)
    }.build().toString()

    private suspend fun fetchRarImageUrls(rar: KemonoFileDto): List<String> = withContext(Dispatchers.IO) {
        val url = rar.dataUrl ?: return@withContext emptyList()
        val cancelSignal = CancelSignal()
        val handle = coroutineContext[Job]?.invokeOnCompletion { if (it != null) cancelSignal.cancel() }
        try {
            getOrIndexRar(url, cancelSignal).imageEntries.map { createUrl("rar", "u" to url, "p" to it.headerPos) }
        } catch (e: CancellationException) {
            throw e
        } catch (_: Exception) {
            emptyList()
        } finally {
            handle?.dispose()
        }
    }

    private suspend fun fetchZipImageUrls(zip: KemonoFileDto): List<String> {
        val url = zip.dataUrl ?: return emptyList()
        val directory = try {
            client.zipDirectory(url, headers)
        } catch (_: Exception) {
            return emptyList()
        }
        return directory.entries
            .sortedRenderableImages { it.name }
            .map { entry ->
                val page = ImageRequest(
                    url,
                    entry.name,
                    entry.localHeaderOffset,
                    entry.compressedSize,
                    entry.method,
                    entry.localHeaderAllowance,
                ).toJsonString()
                createUrl("zip", fragment = page)
            }
    }

    private fun imageExt(fileName: String): String = fileName.ext().let { if (it == "jpg" || it.isEmpty()) "jpeg" else it }

    private fun buildImageResponse(request: Request, fileName: String, body: ResponseBody, contentLength: Int? = null): Response {
        val ext = imageExt(fileName)
        return Response.Builder()
            .request(request)
            .protocol(Protocol.HTTP_1_1)
            .code(200)
            .message("OK")
            .apply { if (contentLength != null) header("Content-Length", contentLength.toString()) }
            .body(body)
            .header("Content-Type", "image/$ext")
            .build()
    }

    private fun executeRangeOrPassthrough(chain: Interceptor.Chain, rangeReq: Request, startPos: Long): Response {
        val resp = chain.proceed(rangeReq)
        if (!resp.isSuccessful) return resp
        return try {
            validateRangeResponse(resp, startPos)
            resp
        } catch (e: IOException) {
            resp.close()
            throw e
        }
    }

    private fun zipInterceptor(chain: Interceptor.Chain): Response {
        val request = chain.request()
        if (request.url.host != LOCAL_HOST || request.url.encodedPath != "/zip") return chain.proceed(request)
        val data = request.url.fragment?.parseAs<ImageRequest>() ?: return chain.proceed(request)
        val rangeReq = request.newBuilder()
            .url(data.url)
            .range(dataRange(data.offset, data.compressedSize, data.localHeaderAllowance))
            .build()
        val resp = executeRangeOrPassthrough(chain, rangeReq, data.offset)
        if (!resp.isSuccessful) return resp
        return try {
            val image = readEntry(resp.rangeSource(), data.compressedSize, data.method).buffer()
            resp.close()
            val mime = "image/${imageExt(data.name)}".toMediaType()
            buildImageResponse(request, data.name, image.asResponseBody(mime))
        } catch (e: Throwable) {
            resp.close()
            if (e is Error) throw e
            throw IOException("Failed to extract ZIP")
        }
    }

    private fun rarInterceptor(chain: Interceptor.Chain): Response {
        val request = chain.request()
        if (request.url.host != LOCAL_HOST || request.url.encodedPath != "/rar") return chain.proceed(request)
        val archiveUrl = request.url.queryParameter("u") ?: return chain.proceed(request)
        val headerPos = request.url.queryParameter("p")?.toLongOrNull() ?: return chain.proceed(request)

        val cancelSignal = CancelSignal { chain.call().isCanceled() }
        return try {
            var indexed = getOrIndexRar(archiveUrl, cancelSignal)
            var entry = indexed.byHeaderPos[headerPos] ?: throw IOException("RAR entry not found at headerPos=$headerPos")
            val mime = "image/${imageExt(entry.filename)}".toMediaType()

            if (entry.packedSize < 0L || (entry.packedSize == 0L && !entry.unpackedSizeUnknown && entry.unpackSize > 0L)) {
                throw IOException("Corrupt RAR entry size at headerPos=$headerPos")
            }
            if (entry.packedSize == 0L && !entry.unpackedSizeUnknown && entry.unpackSize == 0L) {
                val image = extractEntry(okio.Buffer(), entry.payloadPos, entry, cancelSignal)
                return buildImageResponse(request, entry.filename, image.asResponseBody(mime), 0)
            }

            fun fetchEntryResponse(target: IndexedRar, e: RarEntry): Pair<Long, Response> {
                val start = if (e.isRar5) e.payloadPos else e.headerPos
                val rangeReq = request.newBuilder()
                    .url(target.resolvedUrl)
                    .range(start..maxOf(start, e.endPosInclusive))
                    .header("Accept-Encoding", "identity")
                    .cacheControl(NO_STORE_CACHE_CONTROL)
                    .build()
                return start to executeRangeOrPassthrough(chain, rangeReq, start)
            }

            var (rangeStart, resp) = fetchEntryResponse(indexed, entry)
            if (!resp.isSuccessful && resp.code in STALE_URL_HTTP_CODES && indexed.resolvedUrl != archiveUrl) {
                resp.close()
                rarIndexCache.remove(archiveUrl)
                indexed = getOrIndexRar(archiveUrl, cancelSignal, forceRefresh = true)
                entry = indexed.byHeaderPos[headerPos] ?: throw IOException("RAR entry not found at headerPos=$headerPos")
                val refreshed = fetchEntryResponse(indexed, entry)
                rangeStart = refreshed.first
                resp = refreshed.second
            }
            if (!resp.isSuccessful) return resp
            val image = resp.body.use { body -> extractEntry(body.source(), rangeStart, entry, cancelSignal) }
            buildImageResponse(request, entry.filename, image.asResponseBody(mime), image.size.toInt())
        } catch (e: Exception) {
            if (cancelSignal.isCancelled) throw IOException("Canceled", e)
            throw IOException("Failed to extract RAR: ${e.message}", e)
        }
    }

    override fun getImageRequest(page: Page): Request {
        // Page images are cached by the app; keep them out of OkHttp's cache so they don't evict /creators
        return super.getImageRequest(page).newBuilder().cacheControl(NO_STORE_CACHE_CONTROL).build()
    }

    override fun getFilterList(data: JsonElement?): FilterList = getDefaultFilterList(getTypes)

    private fun preferenceCategory(screen: PreferenceScreen, title: String? = null) {
        runCatching {
            (Class.forName("androidx.preference.PreferenceCategory").getConstructor(Context::class.java).newInstance(screen.context) as Preference)
                .also {
                    it.title = title
                    screen.addPreference(it)
                }
        }
    }

    private fun PreferenceScreen.addListPref(
        key: String,
        title: String,
        summary: String,
        entries: Array<String>,
        entryValues: Array<String>,
        defaultValue: String,
        onChange: ((Any?) -> Boolean)? = null,
    ) = ListPreference(context).apply {
        this.key = key
        this.title = title
        this.summary = summary
        this.entries = entries
        this.entryValues = entryValues
        setDefaultValue(defaultValue)
        if (onChange != null) setOnPreferenceChangeListener { _, v -> onChange(v) }
    }.let(::addPreference)

    private fun PreferenceScreen.addSwitchPref(
        key: String,
        title: String,
        summary: String,
        defaultValue: Boolean,
        onChange: ((Any?) -> Boolean)? = null,
    ) = SwitchPreferenceCompat(context).apply {
        this.key = key
        this.title = title
        this.summary = summary
        setDefaultValue(defaultValue)
        if (onChange != null) setOnPreferenceChangeListener { _, v -> onChange(v) }
    }.let(::addPreference)

    override fun setupPreferenceScreen(screen: PreferenceScreen) {
        screen.addListPref(
            POST_PAGES_PREF,
            "Maximum posts to load",
            "Loading more posts costs more time and network traffic.\nCurrently: %s",
            Array(POST_PAGES_MAX) { "${it + 1} pages (${(it + 1) * PAGE_POST_LIMIT} posts)" },
            Array(POST_PAGES_MAX) { (it + 1).toString() },
            POST_PAGES_DEFAULT,
        )
        screen.addListPref(
            POST_DATE_PREF,
            "Preferred Post Date",
            "Choose which date to use for chapters.\nCurrently: %s",
            arrayOf("Added Date", "Published Date", "Edited Date"),
            arrayOf(POST_DATE_ADDED, POST_DATE_PUBLISHED, POST_DATE_EDITED),
            POST_DATE_PUBLISHED,
        )
        if (hasFancards) {
            screen.addSwitchPref(SHOW_FANCARDS_PREF, "Include Fanbox Fancards", "Add a Fancards chapter for Pixiv Fanbox creators.", false)
        }

        preferenceCategory(screen, "Images")
        screen.addListPref(
            INCLUDE_TYPE,
            "Content loading mode",
            "%s",
            arrayOf(
                "Automatic (Whichever has more images)",
                "Archives first (Fallback to images)",
                "Images first (Use archive if preview only)",
                "Archives only (Usually higher quality)",
                "Images only (Including previews)",
                "Everything (Images + Archives)",
            ),
            arrayOf("auto", "auto_archive", "auto_image", "archives", "images", "all"),
            "auto",
        )
        screen.addSwitchPref(
            USE_LOW_RES_IMG,
            "Use low resolution images",
            "Reduce load time significantly by loading thumbnails instead of full-resolution images.",
            false,
        )
        screen.addSwitchPref(
            FALLBACK_LOW_RES_IMG,
            "Fallback to low resolution images",
            "If a full size image fails to load, automatically try loading the low resolution thumbnail instead.",
            true,
        )
    }

    companion object {
        private const val DISCORD = "discord"
        private const val LOCAL_HOST = "127.0.0.1"

        private const val MAX_429_RETRIES = 6
        private const val MAX_INTERVAL_MS = 4_000L
        private const val IDLE_RESET_MS = 60_000L

        private const val PAGE_POST_LIMIT = 50
        private const val PAGE_CREATORS_LIMIT = 50
        const val PROMPT = "You can change how many posts to load in the extension preferences."

        private const val POST_PAGES_PREF = "POST_PAGES"
        private const val POST_PAGES_DEFAULT = "1"
        private const val POST_PAGES_MAX = 200

        private const val FETCHED_PAGES_MEMO = "fetchedPages"
        private const val FETCHED_DATE_MEMO = "fetchedDatePref"
        private const val FETCHED_VERSION_MEMO = "fetchedVersion"
        private const val FETCHED_ARCHIVES_MEMO = "fetchedArchives"
        private const val FETCHED_IMAGES_MEMO = "fetchedImages"

        // Bump when the posts that count as chapters change, so library entries reload their pages once
        private const val CHAPTER_LIST_VERSION = 2

        private const val INCLUDE_TYPE = "INCLUDE_TYPE"
        private const val USE_LOW_RES_IMG = "USE_LOW_RES_IMG"
        private const val FALLBACK_LOW_RES_IMG = "FALLBACK_LOW_RES_IMG"
        private const val SHOW_FANCARDS_PREF = "SHOW_FANCARDS"
        private val STALE_URL_HTTP_CODES = setOf(401, 403, 404, 410, 412)

        private const val POST_DATE_PREF = "POST_DATE_PREF"
        const val POST_DATE_ADDED = "added"
        const val POST_DATE_PUBLISHED = "published"
        const val POST_DATE_EDITED = "edited"
    }
}
