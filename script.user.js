// ==UserScript==
// @name         YouTube Last.fm Scrobbler
// @namespace    https://github.com/mstudio45
// @version      1.0.3
// @description  Scrobble YouTube videos with the right metadata without needing a Last.fm API key.
// @author       mstudio45
// @match        https://www.youtube.com/*
// @icon         https://www.google.com/s2/favicons?sz=64&domain=last.fm
// @updateURL    https://github.com/mstudio45/youtube-lastfm-scrobbler/raw/refs/heads/main/script.user.js
// @downloadURL  https://github.com/mstudio45/youtube-lastfm-scrobbler/raw/refs/heads/main/script.user.js
// @connect      www.last.fm
// @connect      musicbrainz.org
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_registerMenuCommand
// @grant        GM_xmlhttpRequest
// @grant        GM_notification
// @grant        GM_openInTab
// @grant        unsafeWindow
// @run-at       document-start
// @noframes
// ==/UserScript==

(function() {
    // config //
    const configOptions = {
        scrobblePercent: { label: "Scrobble after percent of track played", type: "number", default: 50 },
        musicCategoryOnly: { label: "Only parse videos in the Music category", type: "boolean", default: false },
        onlyMusic: { label: "Only scrobble music videos", type: "boolean", default: true },
        showIndicator: { label: "Show scrobble status next to title", type: "boolean", default: true },
        logs: { label: "Show console logs", type: "boolean", default: true }
    };

    function getConfig(key) {
        return GM_getValue(key, configOptions[key].default);
    }

    // variables //
    const logsEnabled = getConfig("logs");

    const URLS = {
        lastfm: "https://www.last.fm",
        musicbrainz: "https://musicbrainz.org/ws/2"
    };

    const LIMITS = {
        minTrackSeconds: 30,
        albumSeconds: 15 * 60,
        nowPlayingSeconds: 3,

        maxScrobbleSeconds: 240,
        maxPendingAge: 14 * 24 * 60 * 60,

        lookupRetrySeconds: 0.5,
        retrySeconds: 5,
        historySize: 500,
        cacheSize: 1000,

        musicbrainzInterval: 1100,
        musicbrainzQueries: 6,
        musicbrainzRetrySeconds: 2,
        musicbrainzAttempts: 4,
        musicbrainzBrowsePages: 5,
    };

    const PATTERNS = {
        titleJunk: /\s*[(\[\u3010][^)\]\u3011]*\b(official|video|audio|lyrics?|lyric video|visuali[sz]er|hd|hq|4k|mv|m\/v|explicit|color coded|out now|free download|premiere|sub(s|bed|titles?|titled)?|translat(ed|ion)|romaji)\b[^)\]\u3011]*[)\]\u3011]/gi,
        translationSplit: /\s*[(\[\u3010][^)\]\u3011]*\b(sub(s|bed|titles?|titled)?|translat(ed|ion)|romaji)\b[^)\]\u3011]*[)\]\u3011]\s*/i,
        titleSuffix: /\s+(\||\/\/)\s+.*$/,
        features: /\s*[(\[]?\b(feat|ft|featuring)\b\.?\s.*$/i,
        albumStream: /\b(full[\s-]+(album|ep|lp|mixtape|stream)|(album|ep|lp|mixtape)[\s-]+(stream|preview|sampler|medley)|complete\s+album|whole\s+album|xfd|crossfade(\s+demo)?)\b/i,
        albumWord: /\b(ep|lp|album|mixtape)\b/i,

        separators: [/\s+[\p{Pd}~]+\s+/u, /\s*[\u2012-\u2015~]+\s*/u, /\s+-+|-+\s+/, /-/],
        quoted: /^(.+?)(?:\s+["\p{Pi}]|\s*[\u300c\u300e])(.+?)["\p{Pf}\u300d\u300f]/u,

        byArtist: /^(.+)\s+by\s+(.+)$/i,
        byPrefix: /^by\s+/i,
        byCredit: /\b(prod|produced|directed|shot|filmed|edited|mixed|mastered|written|animated|video|art)\.?$/i,

        trailingTag: /\s*[(\[\u3010]([^()\[\]\u3010\u3011]*)[)\]\u3011]$/u,
        variantTag: /\b(remix|rmx|mix|edit|flip|bootleg|vip|cover|version|ver|sped|slowed|nightcore|acoustic|live|instrumental|extended|remaster(ed)?|rework|refix|dub)\b/i,
        creditTag: /^\s*(prod|produced|feat|ft|featuring|with|by)\b/i,
        infoTag: /\b(vol(ume)?|ep|lp|album|compilation|records|recordings|label|release|ost|soundtrack)\b|\d/i,

        topic: /\s+-\s+Topic$/i,
        channelJunk: /(\s+-\s+Topic|VEVO|\s+Official)$/i,
        providedTo: /Provided to YouTube by .+\n\n(.+)/,
        playerResponse: /ytInitialPlayerResponse\s*=\s*(\{.+?\});(?:var|<\/script>)/s,
        embedId: /\/embed\/([\w-]{11})/,
        retryAfter: /^retry-after:\s*(\d+)/im,

        csrf: /name=["']csrfmiddlewaretoken["'][^>]*value=["']([^"']+)|value=["']([^"']+)["'][^>]*name=["']csrfmiddlewaretoken/,
        username: /class="[^"]*auth-link[^"]*"[^>]*href="\/user\/([^"\/]+)"|href="\/user\/([^"\/]+)"[^>]*class="[^"]*auth-link/,
        lastfmError: /encountered a problem/i
    };

    const hookedEvents = new WeakSet();
    const videoEvents = ["timeupdate", "loadedmetadata", "play", "playing", "pause", "seeking", "seeked", "waiting", "ratechange"];

    const lookups = new Map();
    const queryCache = new Map();

    let currentVideo = null;
    let nowPlayingTrack = null;
    let lastUrl = location.href;
    let lastMismatch = null;
    let lastElementKey = null;

    let musicbrainzQueue = Promise.resolve();

    let sending = false;
    let csrfToken = null;
    let loginWarned = false;

    // utils //
    function sleep(milliseconds) {
        return new Promise(resolve => setTimeout(resolve, milliseconds));
    }

    function log(level, text) {
        if (!logsEnabled) return;

        const prefix = "[Last.fm Scrobbler]";
        switch (level) {
            case "error":
                console.warn(`${prefix} ❌`, text);
                break;
            case "success":
                console.log(`${prefix} ✅`, text);
                break;
            case "warning":
                console.warn(`${prefix} ⚠️`, text);
                break;
            case "debug":
                console.debug(prefix, text);
                break;
            default:
                console.info(`${prefix} ℹ️`, text);
        }
    }

    function logFailure(action, error) {
        if (!error.loggedOut) return log("error", `${action} failed: ${error.message}`);
        if (loginWarned) return log("warning", `${action} failed: ${error.message}`);

        const text = "You are not logged in to Last.fm. Click here to log in.";
        loginWarned = true;

        log("error", text);
        GM_notification({ title: "Last.fm Scrobbler", text, timeout: 10000, onclick: openLogin });
    }

    function openLogin() {
        GM_openInTab(`${URLS.lastfm}/login`, { active: true });
    }

    function httpRequest(method, url, data, headers = {}) {
        return new Promise((resolve, reject) => {
            GM_xmlhttpRequest({
                method,
                url,
                headers,
                data: data ? new URLSearchParams(data).toString() : undefined,
                anonymous: false,
                timeout: 15000,
                onload: resolve,
                onerror: () => reject(new Error("Network error")),
                onabort: () => reject(new Error("Request aborted")),
                ontimeout: () => reject(new Error("Request timed out"))
            });
        });
    }

    function lastfmError(message, loggedOut) {
        csrfToken = null;
        return Object.assign(new Error(message), { loggedOut });
    }

    // last.fm web //
    async function checkLogin() {
        const page = (await httpRequest("GET", `${URLS.lastfm}/`)).responseText;
        const match = page.match(PATTERNS.csrf);
        if (page.includes("site-auth--anon") || !match) throw lastfmError("Not logged in to Last.fm.", true);

        csrfToken = match[1] || match[2];
        const user = page.match(PATTERNS.username);
        const username = user ? user[1] || user[2] : null;
        log("info", `Logged in to Last.fm${username ? ` as ${username}` : ""}.`);
    }

    async function lastfmPost(path, data) {
        if (!csrfToken) await checkLogin();

        const payload = { ajax: 1, csrfmiddlewaretoken: csrfToken, ...data };
        const headers = {
            "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
            "X-Requested-With": "XMLHttpRequest",
            "X-CSRFToken": csrfToken,
            "Origin": URLS.lastfm,
            "Referer": `${URLS.lastfm}/`
        };

        const response = await httpRequest("POST", URLS.lastfm + path, payload, headers);
        const body = response.responseText || "";
        log("debug", `POST ${path} returned ${response.status}: ${body.replace(/\s+/g, " ").trim().slice(0, 200) || "(empty body)"}`);

        if (response.status === 403) throw lastfmError("Last.fm rejected the session (403).", true);
        if (response.status < 200 || response.status >= 300) throw lastfmError(`Last.fm returned status ${response.status}.`, false);
        if (PATTERNS.lastfmError.test(body)) throw lastfmError("Last.fm rejected the request, make sure you are logged in.", true);

        return response;
    }

    // scrobbler //
    function getPending() {
        const minTimestamp = Date.now() / 1000 - LIMITS.maxPendingAge;
        return GM_getValue("pending", []).filter(entry => entry.timestamp > minTimestamp);
    }

    async function sendScrobbles() {
        if (sending) return;
        sending = true;

        try {
            let pending = getPending();
            while (pending.length > 0) {
                const { artist, track, duration, timestamp } = pending[0];
                log("info", `Scrobbling ${artist} - ${track}...`);

                await lastfmPost("/player/scrobble", { artist, track, duration, timestamp });
                log("success", `Scrobbled ${artist} - ${track}.`);

                pending = getPending().filter(entry => entry.timestamp !== timestamp);
                GM_setValue("pending", pending);
            }
        } catch (error) {
            if (error.loggedOut) logFailure("Scrobble", error);
            else log("warning", `Scrobble failed, retrying in ${LIMITS.retrySeconds} seconds: ${error.message}`);
        } finally {
            sending = false;
        }
    }

    async function sendNowPlaying(target) {
        const { artist, track, duration } = target.metadata;
        target.nowPlaying = true;
        nowPlayingTrack = { artist, track };
        log("debug", `Sending now playing for ${artist} - ${track}...`);

        try {
            await lastfmPost("/player/now-playing", { artist, track, duration });
            log("success", `Set now playing to ${artist} - ${track}.`);
        } catch (error) {
            logFailure("Now Playing", error);
        }
    }

    async function clearNowPlaying() {
        if (!nowPlayingTrack) return;

        const { artist, track } = nowPlayingTrack;
        nowPlayingTrack = null;

        try {
            await lastfmPost("/player/now-playing", { artist, track, duration: 5 });
            log("debug", `Cleared now playing for ${artist} - ${track}.`);
        } catch (error) {
            logFailure("Clear Now Playing", error);
        }
    }

    // title parsing //
    function cleanTitle(text) {
        return text
            .replace(PATTERNS.titleJunk, "")
            .replace(PATTERNS.titleSuffix, "")
            .replace(/^["']|["']$/g, "")
            .replace(/\s{2,}/g, " ")
            .trim();
    }

    function cleanArtist(text) {
        return text.replace(PATTERNS.channelJunk, "").trim();
    }

    function normalize(text) {
        return text
            .replace(PATTERNS.features, "")
            .toLowerCase()
            .replace(/\brmx\b/g, "remix")
            .normalize("NFKD")
            .replace(/(?![\u3099\u309a])\p{M}/gu, "")
            .normalize("NFC")
            .replace(/['\u2019]/g, "")
            .replace(/[^\p{L}\p{N}]+/gu, " ")
            .trim();
    }

    function guessTrack(cleaned, parts, author) {
        const quoted = cleaned.match(PATTERNS.quoted);
        if (quoted) return { artist: quoted[1].trim(), track: quoted[2].trim() };
        if (parts.length < 2) return { artist: cleanArtist(author), track: cleaned };

        const reversed = normalize(parts.at(-1)) === normalize(cleanArtist(author)) && normalize(parts[0]) !== normalize(cleanArtist(author));
        return reversed ? { artist: parts.at(-1), track: parts[0] } : { artist: parts[0], track: parts.at(-1) };
    }

    function splitBy(text) {
        const match = text.match(PATTERNS.byArtist);
        if (!match || PATTERNS.byCredit.test(match[1])) return null;

        return [match[2].trim(), match[1].trim()];
    }

    function splitTitle(text, author) {
        const channel = normalize(cleanArtist(author));
        for (const [index, separator] of PATTERNS.separators.entries()) {
            const parts = text.split(separator).map(part => part.trim()).filter(Boolean);
            if (parts.length < 2) continue;
            if (index === PATTERNS.separators.length - 1 && (parts.length !== 2 || (!/\s/.test(text) && !parts.some(part => normalize(part) === channel)))) continue;

            const byIndex = parts.findIndex((part, partIndex) => partIndex > 0 && PATTERNS.byPrefix.test(part));
            if (byIndex === -1) return parts;
            return [parts[byIndex].replace(PATTERNS.byPrefix, ""), ...parts.filter((_, partIndex) => partIndex !== byIndex)];
        }

        return splitBy(text) || [text];
    }

    function splitTranslation(text) {
        const match = text.match(PATTERNS.translationSplit);
        if (!match || match.index === 0) return [text];

        const original = text.slice(0, match.index).trim();
        const translated = text.slice(match.index + match[0].length).trim();
        return translated ? [original, translated] : [text];
    }

    function peelTags(text) {
        const tags = [];
        let base = text;
        let match;
        while ((match = base.match(PATTERNS.trailingTag)) && match.index > 0) {
            tags.unshift(match[1].trim());
            base = base.slice(0, match.index).trim();
        }

        return { base, tags: tags.filter(Boolean) };
    }

    // musicbrainz //
    async function fetchMusicBrainz(path) {
        const url = `${URLS.musicbrainz}/${path}&fmt=json`;
        const headers = { "Accept": "application/json", "User-Agent": `YouTubeLastfmScrobbler/${GM_info.script.version}` };

        for (let attempt = 1; ; attempt++) {
            const readyAt = Math.max(Date.now(), GM_getValue("musicbrainzReadyAt", 0));
            GM_setValue("musicbrainzReadyAt", readyAt + LIMITS.musicbrainzInterval);

            await sleep(readyAt - Date.now());
            log("debug", `MusicBrainz request: ${decodeURIComponent(path)}`);

            try {
                const response = await httpRequest("GET", url, null, headers);
                if (response.status === 503 || response.status === 429) {
                    const retryAfter = Number(response.responseHeaders?.match(PATTERNS.retryAfter)?.[1]);
                    throw Object.assign(new Error(`MusicBrainz returned ${response.status}`), { retryAfter });
                }

                if (response.status !== 200) {
                    log("debug", `MusicBrainz returned ${response.status} for request: ${decodeURIComponent(path)}`);
                    return {};
                }

                return JSON.parse(response.responseText);
            } catch (error) {
                const backoff = error.retryAfter || LIMITS.musicbrainzRetrySeconds * 2 ** (attempt - 1);
                const pausedUntil = Math.max(GM_getValue("musicbrainzReadyAt", 0), Date.now() + backoff * 1000);
                GM_setValue("musicbrainzReadyAt", pausedUntil);

                if (attempt >= LIMITS.musicbrainzAttempts) throw error;
                log("debug", `MusicBrainz request failed (${error.message}), retrying in ${backoff} seconds.`);
            }
        }
    }

    function requestMusicBrainz(path) {
        if (queryCache.has(path)) return queryCache.get(path);

        const request = musicbrainzQueue.then(() => fetchMusicBrainz(path));
        musicbrainzQueue = request.catch(() => queryCache.delete(path));
        queryCache.set(path, request);

        return request;
    }

    async function searchMusicBrainz(query) {
        const data = await requestMusicBrainz(`recording?limit=25&query=${encodeURIComponent(query)}`);
        return data.recordings || [];
    }

    async function searchTrack(title, author, description, duration, strict, allowFallback) {
        const cleaned = cleanTitle(title);
        const { base, tags } = peelTags(cleaned);
        const variants = tags.filter(tag => PATTERNS.variantTag.test(tag) && !PATTERNS.creditTag.test(tag));
        const songTag = tags.find(tag => !PATTERNS.variantTag.test(tag) && !PATTERNS.creditTag.test(tag) && !PATTERNS.infoTag.test(tag));

        const byTag = tags.find(tag => PATTERNS.byPrefix.test(tag));
        const splitParts = splitTitle(base, author);
        const baseParts = byTag && splitParts.length < 2 ? [byTag.replace(PATTERNS.byPrefix, ""), base] : splitParts;
        const parts = songTag && baseParts.length >= 2 ? [...baseParts, songTag] : baseParts;

        const guess = guessTrack(base, parts, author);
        const variantTrack = variants.length > 0 ? `${guess.track} ${variants.map(tag => `(${tag})`).join(" ")}` : null;
        const fallback = variantTrack ? { ...guess, track: variantTrack } : guess;

        const phrase = (text) => `"${text.replace(PATTERNS.features, "").replace(/["\\]/g, "\\$&")}"`;
        const terms = (text) => {
            const words = normalize(text);
            return words ? `(${words.split(" ").join(" AND ")})` : phrase(text);
        };
        const queries = [...new Set([
            variantTrack && `recording:${terms(variantTrack)} AND artist:${phrase(guess.artist)}`,
            `recording:${phrase(guess.track)} AND artist:${phrase(guess.artist)}`,
            PATTERNS.byArtist.test(base) && `recording:${phrase(base)}`,
            songTag && parts.length >= 3 && `recording:${phrase(parts[1])} AND artist:${phrase(parts[0])}`,
            parts.length >= 2 && `recording:${phrase(guess.artist)} AND artist:${phrase(guess.track)}`,
            variantTrack && `recording:${terms(variantTrack)}`,
            `recording:${phrase(guess.track)}`,
            `recording:${terms(guess.track)} AND artist:${terms(guess.artist)}`,
            guess.track !== base && `recording:${phrase(base)}`
        ].filter(Boolean))].slice(0, LIMITS.musicbrainzQueries);
        const partTexts = parts.map(normalize);
        const trackTexts = new Set([guess.track, variantTrack, songTag].filter(Boolean).map(normalize));

        const titleText = ` ${normalize(cleaned)} `;
        const channelText = ` ${normalize(cleanArtist(author))} `;
        const descriptionText = ` ${normalize(description)} `;

        const variantTexts = variants.map(normalize);
        const hasVariants = (name) => variantTexts.every(variant => ` ${name} `.includes(` ${variant} `));

        let best = null;
        const artistMatched = () => best?.artistScore === 2;
        const done = () => artistMatched() && best.complete;
        const creditScore = (credit) => {
            const artist = ` ${normalize(credit.name)} `;
            if (titleText.includes(artist) || channelText.includes(artist)) return 2;
            return descriptionText.includes(artist) ? 1 : 0;
        };
        const rank = (recordings, knownArtist) => {
            for (const recording of recordings) {
                const credits = (recording["artist-credit"] || []).filter(credit => normalize(credit.name));
                const name = normalize(recording.title);
                if (!name || credits.length === 0 || !titleText.includes(` ${name} `)) continue;

                const artistScore = knownArtist ? 2 : Math.max(...credits.map(creditScore));
                if (artistScore === 0 && titleText.trim() !== name && !trackTexts.has(name)) continue;

                const complete = hasVariants(name);
                const durationMatch = recording.length && Math.abs(recording.length / 1000 - duration) < 10;
                const partIndex = partTexts.indexOf(name);
                const partBonus = partIndex === -1 ? 0 : partIndex === 0 || partIndex === parts.length - 1 ? 0.5 : -0.5;
                const score = artistScore + name.length / titleText.trim().length + partBonus + (trackTexts.has(name) ? 0.5 : 0) + (complete ? 1 : 0) + (durationMatch ? 0.5 : 0);
                if (best && (score < best.score || (score === best.score && recording.score <= best.searchScore))) continue;

                const artist = credits.map(credit => credit.name + (credit.joinphrase || "")).join("").replace(PATTERNS.features, "").trim();
                best = { score, artistScore, complete, durationMatch, searchScore: recording.score, artist, track: recording.title };
            }
        };

        for (const query of queries) {
            if (done()) break;

            try {
                rank(await searchMusicBrainz(query), false);
            } catch (error) {
                if (best) break;
                throw error;
            }
        }

        const artistName = normalize(guess.artist);
        if (!artistMatched() && artistName) {
            const isArtist = (artist) => {
                const names = [artist.name, ...(artist.aliases || []).map(alias => alias.name)];
                return names.some(name => normalize(name) === artistName);
            };

            try {
                const artistQuery = `artist:${phrase(guess.artist)} OR alias:${phrase(guess.artist)}`;
                const found = await requestMusicBrainz(`artist?limit=10&query=${encodeURIComponent(artistQuery)}`);
                const artists = (found.artists || []).filter(isArtist).slice(0, 2);

                for (const artist of artists) {
                    if (artistMatched()) break;

                    const trackQuery = `recording:${terms(guess.track)} AND arid:${artist.id}`;
                    rank(await searchMusicBrainz(trackQuery), true);

                    for (let offset = 0; offset < LIMITS.musicbrainzBrowsePages * 100; offset += 100) {
                        if (artistMatched()) break;

                        log("debug", `Browsing recordings of ${artist.name} (${artist.id}) from ${offset}.`);
                        const page = await requestMusicBrainz(`recording?artist=${artist.id}&inc=artist-credits&limit=100&offset=${offset}`);
                        rank(page.recordings || [], true);

                        if (offset + 100 >= (page["recording-count"] || 0)) break;
                    }
                }
            } catch (error) {
                if (!best) throw error;
            }
        }

        const confident = best && ((best.artistScore === 2 && (best.durationMatch || best.searchScore >= 90)) || (best.artistScore === 1 && best.durationMatch && best.searchScore >= 90));
        if (strict && !confident) {
            if (best) log("debug", `Best MusicBrainz match ${best.artist} - ${best.track} is not confident enough for a non-Music video, ignoring.`);
            return null;
        }
        if (!best) return allowFallback ? fallback : null;
        if (best.complete) return { artist: best.artist, track: best.track };
        return { artist: best.artist, track: `${best.track} ${variants.map(tag => `(${tag})`).join(" ")}` };
    }

    // metadata //
    function pageElement(selector) {
        const element = unsafeWindow.document.querySelector(selector);
        return element?.wrappedJSObject || element;
    }

    function getPlayer() {
        return pageElement("#movie_player");
    }

    async function getPlayerResponse(videoId) {
        const sources = [getPlayer()?.getPlayerResponse?.(), pageElement("ytd-watch-flexy")?.playerData, unsafeWindow.ytInitialPlayerResponse];
        const local = sources.find(source => source?.videoDetails?.videoId === videoId);
        if (local) return local;

        log("debug", `Player data for ${videoId} not available, fetching watch page...`);

        const page = await fetch(`/watch?v=${videoId}`, { credentials: "include", signal: AbortSignal.timeout(15000) }).then(response => response.text());
        const json = page.match(PATTERNS.playerResponse)?.[1];
        const parsed = json ? JSON.parse(json) : null;
        return parsed?.videoDetails?.videoId === videoId ? parsed : null;
    }

    async function getMetadata(videoId) {
        const response = await getPlayerResponse(videoId);
        const details = response?.videoDetails;
        if (!details) return undefined;
        if (details.isLive) return { skipped: "Live streams are not scrobbled." };

        const title = details.title.normalize("NFKC");
        const author = details.author.normalize("NFKC");
        const description = (details.shortDescription || "").normalize("NFKC");
        const duration = Number(details.lengthSeconds);
        const category = response.microformat?.playerMicroformatRenderer?.category || null;
        if (getConfig("musicCategoryOnly") && category !== "Music") return { skipped: `The video is in the ${category || "unknown"} category, not Music.` };
        if (PATTERNS.albumStream.test(title) || (PATTERNS.albumWord.test(title) && duration >= LIMITS.albumSeconds)) return { skipped: "The video looks like a full album or EP stream." };

        const pageReady = document.querySelector("ytd-watch-flexy")?.getAttribute("video-id") === videoId;
        const attributes = pageReady ? document.querySelectorAll("ytd-watch-metadata ytd-video-description-music-section-renderer yt-video-attribute-view-model") : [];
        if (attributes.length === 1) {
            const track = attributes[0].querySelector(".yt-video-attribute-view-model__title")?.textContent.trim();
            const artist = attributes[0].querySelector(".yt-video-attribute-view-model__subtitle")?.textContent.trim();
            if (track && artist) return { artist, track, duration, category };
        }

        const provided = description.match(PATTERNS.providedTo)?.[1].split(" \u00b7 ") || [];
        if (provided.length >= 2) return { artist: provided[1].trim(), track: provided[0].trim(), duration, category };
        if (PATTERNS.topic.test(author)) return { artist: cleanArtist(author), track: title, duration, category };

        const strict = getConfig("onlyMusic") && category !== "Music";
        const titles = splitTranslation(title);
        if (titles.length > 1) log("debug", `Video ${videoId} has a translated title, searching "${titles.join("\" and \"")}".`);

        let result = null;
        for (const part of titles) {
            result = await searchTrack(part, author, description, duration, strict, false);
            if (result) break;
        }
        if (!result && category === "Music") result = await searchTrack(titles[0], author, description, duration, strict, true);
        if (!result && category !== "Music") log("debug", `No MusicBrainz match for video ${videoId}, and it is in the ${category || "unknown"} category, not Music.`);

        return result ? { ...result, duration, category } : null;
    }

    function getCache() {
        return GM_getValue("cache", {});
    }

    function setCache(videoId, metadata) {
        const entries = Object.entries(getCache()).filter(([id]) => id !== videoId);
        GM_setValue("cache", Object.fromEntries([...entries, [videoId, metadata]].slice(-LIMITS.cacheSize)));
    }

    function lookupMetadata(videoId) {
        const cache = getCache();
        if (videoId in cache) {
            log("debug", `Using cached song for video ${videoId}.`);
            return Promise.resolve(cache[videoId]);
        }
        if (lookups.has(videoId)) return lookups.get(videoId);

        log("debug", `Looking up song for video ${videoId}...`);
        const lookup = getMetadata(videoId).then(metadata => {
            if (metadata !== undefined && !metadata?.skipped) setCache(videoId, metadata);
            return metadata;
        }).finally(() => lookups.delete(videoId));

        lookups.set(videoId, lookup);
        return lookup;
    }

    // player detection //
    function getPageId() {
        return location.pathname === "/watch" ? new URLSearchParams(location.search).get("v") : null;
    }

    function hookEvent(target) {
        if (hookedEvents.has(target)) return;

        hookedEvents.add(target);
        for (const eventName of videoEvents) target.addEventListener(eventName, onVideoEvent, true);
    }

    function getDocuments(frameWindow = unsafeWindow, frames = [], result = [], depth = 0) {
        let frameDocument = null;
        try { frameDocument = frameWindow.document; } catch {}
        if (frameDocument) result.push({ frameDocument, frames });
        if (depth >= 4) return result;

        const iframes = frameDocument ? [...frameDocument.querySelectorAll("iframe")] : [];
        for (let index = 0; index < frameWindow.frames.length; index++) {
            const childWindow = frameWindow.frames[index];
            const iframe = iframes.find(item => item.contentWindow === childWindow);
            getDocuments(childWindow, iframe ? [...frames, iframe] : frames, result, depth + 1);
        }

        return result;
    }

    function isVisible(element) {
        const bounds = element.getBoundingClientRect();
        if (!element.isConnected || bounds.width < 1 || bounds.height < 1) return false;
        if (element.checkVisibility) return element.checkVisibility({ visibilityProperty: true, opacityProperty: true });

        const style = element.ownerDocument.defaultView.getComputedStyle(element);
        return style.display !== "none" && style.visibility !== "hidden" && style.opacity !== "0";
    }

    function getPlayers() {
        const players = [];
        for (const { frameDocument, frames } of getDocuments()) {
            hookEvent(frameDocument);

            for (const element of frameDocument.querySelectorAll(".html5-video-player")) {
                const player = element.wrappedJSObject || element;
                const videos = [...player.querySelectorAll("video")].filter(video => video.src || video.currentSrc || video.srcObject);
                const video = videos.find(item => !item.paused) || videos[0];
                if (!video) continue;

                const visible = frames.every(isVisible) && isVisible(player);
                const videoId = player.getVideoData?.()?.video_id || frameDocument.location.href.match(PATTERNS.embedId)?.[1];
                const source = frames.length ? frames[0].closest("[id]")?.id || "iframe" : "page";
                players.push({ player, video, source, visible, videoId });
            }
        }

        return players;
    }

    function getActive() {
        const pageId = getPageId();
        if (!pageId) return null;

        const players = getPlayers();
        const matching = players.filter(item => item.videoId === pageId);
        const visible = matching.filter(item => item.visible);
        const active = visible.find(item => !item.video.paused && !item.player.classList.contains("ad-showing")) || visible.find(item => !item.video.paused) || visible[0];
        if (!active) {
            const playerId = players.find(item => item.videoId)?.videoId;
            const reason = matching.length ? `${matching.length} player(s) found for video ${pageId} but none are visible, waiting...` : playerId ? `Player is on video ${playerId} but the page is on ${pageId}, waiting...` : null;
            if (reason && lastMismatch !== reason) log("debug", reason);

            lastMismatch = reason;
            if (currentVideo?.videoId === pageId) {
                currentVideo.element = null;
                reportStall("no visible player for this video");
            }

            return null;
        }

        lastMismatch = null;
        const elementKey = `${active.source} #${active.player.id || "?"}, ${visible.length} visible, ${matching.length}/${players.length} players match`;
        if (elementKey !== lastElementKey) log("debug", `Using player ${elementKey} for video ${pageId}.`);

        lastElementKey = elementKey;
        return { videoId: pageId, player: active.player, video: active.video, ad: active.player.classList.contains("ad-showing") };
    }

    // video tracking //
    function getScrobbleThreshold(duration) {
        return Math.min(duration * (getConfig("scrobblePercent") / 100), LIMITS.maxScrobbleSeconds);
    }

    function resetVideo() {
        if (!currentVideo) return;

        log("debug", `Stopped watching video ${currentVideo.videoId}.`);
        currentVideo = null;
    }

    function startVideo(videoId, video, now) {
        currentVideo = {
            videoId,
            startedAt: Math.floor(now / 1000),
            played: 0,
            lastTime: video.currentTime,
            lastTick: now,
            retryAt: 0,
            state: "waiting",
            metadata: null,
            nowPlaying: false
        };
        log("debug", `Watching video ${videoId}.`);
    }

    function skipVideo(target, reason) {
        target.state = "done";
        target.skipReason = reason;
        log("info", `Not scrobbling video ${target.videoId}. ${reason}`);
    }

    async function resolveVideo(target) {
        target.state = "resolving";

        let metadata;
        let retryDelay = LIMITS.lookupRetrySeconds;
        try {
            metadata = await lookupMetadata(target.videoId);
        } catch (error) {
            retryDelay = LIMITS.retrySeconds;
            log("warning", `Song lookup for video ${target.videoId} failed, retrying in ${retryDelay} seconds: ${error.message}`);
        }

        if (currentVideo !== target) return log("debug", `Lookup for video ${target.videoId} finished after the video changed, ignoring result.`);
        if (metadata === undefined) {
            if (!target.retryLogged) log("debug", `Video details for ${target.videoId} are not available yet, retrying...`);
            target.retryLogged = true;
            target.state = "waiting";
            target.retryAt = Date.now() + retryDelay * 1000;
            return;
        }

        if (!metadata) return skipVideo(target, "No matching song was found.");
        if (metadata.skipped) return skipVideo(target, metadata.skipped);
        if (getConfig("musicCategoryOnly") && metadata.category && metadata.category !== "Music") return skipVideo(target, `The video is in the ${metadata.category} category, not Music.`);
        if (metadata.duration < LIMITS.minTrackSeconds) return skipVideo(target, `The video is shorter than ${LIMITS.minTrackSeconds} seconds.`);

        target.metadata = metadata;
        target.state = "ready";
        log("info", `Detected video ${target.videoId} as ${metadata.artist} - ${metadata.track}, scrobbling after ${Math.round(getScrobbleThreshold(metadata.duration))} seconds of playback.`);
        checkVideo(target);
    }

    function checkUrl() {
        if (location.href === lastUrl) return;
        lastUrl = location.href;

        const videoId = getPageId();
        if (currentVideo && currentVideo.videoId !== videoId) resetVideo();
        if (!videoId) clearNowPlaying();
    }

    function finishVideo(target) {
        target.state = "done";

        const { artist, track, duration } = target.metadata;
        const entry = { artist, track, duration, timestamp: target.startedAt };

        const history = GM_getValue("history", []);
        const isDuplicate = history.some(item =>
            item.artist.toLowerCase() === artist.toLowerCase() &&
            item.track.toLowerCase() === track.toLowerCase() &&
            Math.abs(item.timestamp - entry.timestamp) < duration * 0.9
        );
        if (isDuplicate) return skipVideo(target, `${artist} - ${track} was already scrobbled recently.`);

        GM_setValue("history", [...history, entry].slice(-LIMITS.historySize));
        GM_setValue("pending", [...getPending(), entry]);

        sendScrobbles();
    }

    function checkVideo(target) {
        if (target.state !== "ready") return;
        if (!target.nowPlaying && target.played >= LIMITS.nowPlayingSeconds) sendNowPlaying(target);
        if (target.played >= getScrobbleThreshold(target.metadata.duration)) finishVideo(target);
    }

    function reportStall(reason) {
        if (!currentVideo || currentVideo.state === "done" || currentVideo.stall === reason) return;

        currentVideo.stall = reason;
        if (reason) log("debug", `Not counting playback of video ${currentVideo.videoId} (${Math.floor(currentVideo.played)}s counted, state ${currentVideo.state}): ${reason}.`);
    }

    function trackProgress(video, now) {
        const progressed = video.currentTime - currentVideo.lastTime;
        const maxProgress = (now - currentVideo.lastTick) / 1000 * video.playbackRate + 1;

        currentVideo.lastTick = now;
        currentVideo.lastTime = video.currentTime;
        if (video.paused) return reportStall("video is paused");
        if (video.seeking) return reportStall("video is seeking");
        if (progressed <= 0) return progressed < 0 ? reportStall(`video time went back by ${(-progressed).toFixed(1)}s`) : undefined;
        if (progressed > maxProgress) return reportStall(`video time jumped by ${progressed.toFixed(1)}s`);

        currentVideo.played += progressed;
        reportStall(null);
    }

    function updateVideo() {
        const active = getActive();
        if (!active) return;

        const { videoId, video, ad } = active;
        const now = Date.now();
        const replayed = !ad && currentVideo?.state === "done" && video.currentTime < LIMITS.nowPlayingSeconds && currentVideo.lastTime > video.currentTime + 10;
        if (currentVideo?.videoId !== videoId || replayed) startVideo(videoId, video, now);

        if (ad) {
            currentVideo.element = null;
            reportStall("an ad is playing");
        } else if (currentVideo.element === video) trackProgress(video, now);
        else Object.assign(currentVideo, { element: video, lastTick: now, lastTime: video.currentTime });

        if (currentVideo.state === "waiting" && now >= currentVideo.retryAt) {
            resolveVideo(currentVideo).catch(error => {
                log("error", `Song lookup stopped unexpectedly: ${error.stack || error.message}`);
                if (currentVideo) Object.assign(currentVideo, { state: "waiting", retryAt: Date.now() + LIMITS.retrySeconds * 1000 });
            });
        }
        checkVideo(currentVideo);
    }

    function onVideoEvent(event) {
        if (event.target.tagName === "VIDEO") updateVideo();
    }

    // indicator //
    function updateIndicator() {
        const title = document.querySelector("ytd-watch-metadata #title h1");
        const visible = getConfig("showIndicator") && title && currentVideo?.videoId === getPageId();

		let dot = document.getElementById("lastfm-scrobbler-status");
        if (!visible) return dot?.remove();

        if (!dot) {
            dot = document.createElement("span");
            dot.id = "lastfm-scrobbler-status";
            dot.setAttribute("role", "img");
            dot.style.cssText = `
                display: inline-block;
                width: 0.45em;
                height: 0.45em;
                flex-shrink: 0;
                align-self: center;
                margin-left: 0.4em;
                border: 0.1em solid;
                border-radius: 50%;
                box-sizing: border-box;
                vertical-align: 0.12em;
            `;
        }

        const text = title.querySelector("yt-formatted-string");
        if (text && dot.previousSibling !== text) text.after(dot);
        if (!text && dot.parentElement !== title) title.append(dot);

        const { metadata, skipReason, state, played, startedAt } = currentVideo;
        const song = metadata && `${metadata.artist} - ${metadata.track}`;
        const grey = "var(--yt-spec-text-secondary, #606060)";

        let status = { color: grey, filled: true, label: "Looking up the song." };
        if (skipReason) {
            status = { color: grey, filled: false, label: `Not scrobbling. ${skipReason}` };
        } else if (state === "done" && getPending().some(entry => entry.timestamp === startedAt)) {
            status = { color: "#d93025", filled: true, label: `Could not scrobble ${song}, retrying.` };
        } else if (state === "done") {
            status = { color: "#1e8e3e", filled: true, label: `Scrobbled ${song}.` };
        } else if (state === "ready") {
            const remaining = Math.max(0, Math.ceil(getScrobbleThreshold(metadata.duration) - played));
            status = { color: "#f29900", filled: true, label: `${song} will be scrobbled after ${remaining} more seconds of playback.` };
        }

        dot.style.borderColor = status.color;
        dot.style.background = status.filled ? status.color : "transparent";
        dot.setAttribute("aria-label", status.label);
        dot.title = status.label;
    }

    // menu handler //
    GM_registerMenuCommand("Open Last.fm login", openLogin);

    GM_registerMenuCommand("Clear cache", () => {
        const count = Object.keys(getCache()).length;
        GM_setValue("cache", {});
        lookups.clear();
        queryCache.clear();
        resetVideo();
        log("info", `Cleared ${count} cached song lookups.`);
    });

    GM_registerMenuCommand("Show current configuration", () => {
        const lines = Object.keys(configOptions).map(key => `${configOptions[key].label}: ${JSON.stringify(getConfig(key))}`);
        alert(`Current configuration:\n\n${lines.join("\n")}\nPending scrobbles: ${getPending().length}`);
    });

    for (const key of Object.keys(configOptions)) {
        const option = configOptions[key];
        if (option.type === "boolean") {
            GM_registerMenuCommand(`[${getConfig(key) ? "✅" : "❌"}] ${option.label}`, () => {
                GM_setValue(key, !getConfig(key));
                window.location.reload();
            });
            continue;
        }

        GM_registerMenuCommand(`Set ${option.label}`, () => {
            const input = prompt(`${option.label}\nLeave empty to reset to default (${JSON.stringify(option.default)}).`, String(getConfig(key)));
            if (input === null) return;
            if (input === "") return GM_setValue(key, option.default);

            const value = Number(input);
            if (!Number.isFinite(value) || value <= 0 || value > 100) return log("error", `"${input}" is not a valid number. Enter a value from 1 to 100.`);

            GM_setValue(key, value);
        });
    }

    // listeners //
    log("info", `Starting script v${GM_info.script.version.replace(/^v/, "")}...`);
    hookEvent(unsafeWindow.document);

    window.addEventListener("popstate", checkUrl);
    window.addEventListener("pagehide", clearNowPlaying);
    window.addEventListener("online", sendScrobbles);

    setInterval(checkUrl, 250);
    setInterval(updateVideo, 1000);
    setInterval(updateIndicator, 3000);
    setInterval(sendScrobbles, LIMITS.retrySeconds * 1000);
    checkLogin().then(sendScrobbles).catch(error => logFailure("Last.fm login check", error));
})();
