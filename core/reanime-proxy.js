// ReAnime / FlixCloud playback proxy.
//
// FlixCloud serves manifests as Base64 + XOR payloads, and segments may be
// wrapped in PNG/WebP containers or served as raw AES-128 ciphertext under
// fake .png/.web extensions, so the raw stream URLs are not playable by a
// standard HLS player. This module resolves an episode through the reanime
// provider, decodes manifests with the returned playlist_key, unwraps image
// segments when present, and rewrites every playlist URI (including AES key
// URIs) to point back through the proxy.
//
// Routes (wired in index.js):
//   GET /proxy/reanime/:id/sub|dub/:ep?server=HD-1|HD-2  -> decoded master playlist
//   GET /proxy/reanime/fetch?url=<encoded>&key=<b64>     -> decoded child playlists / segments / keys

import reanimeHandler from "../providers/reanime.js";

const UA =
  "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36";
const FLIX_HEADERS = {
  "User-Agent": UA,
  Referer: "https://flixcloud.cc/",
  Origin: "https://flixcloud.cc",
};

// Restrict the generic fetch route to FlixCloud hosts, its subtitle CDN, and
// its rotating segment vaults (vault-NN.<name>cdn.<tld>) so the proxy cannot
// be abused as an open relay.
const ALLOWED_HOST = /(?:^|\.)(?:flixcloud\.cc|subtites4you\.com)$/i;
const VAULT_CDN_HOST = /^vault-\d+\.[a-z0-9-]*cdn\.[a-z]{2,}$/i;

const UPSTREAM_TIMEOUT_MS = 20_000;
const RESOLVE_TTL_MS = 60_000;

const IMAGE_XOR_KEY = Uint8Array.from([
  157, 42, 241, 71, 179, 142, 92, 112, 166, 25, 228, 59, 216, 98, 15, 197,
]);

const resolvedCache = new Map();

function proxyJson(data, status = 200) {
  return new Response(JSON.stringify(data, null, 2), {
    status,
    headers: {
      "Content-Type": "application/json",
      "Access-Control-Allow-Origin": "*",
      "Cache-Control": "no-store",
    },
  });
}

// Returns plaintext #EXTM3U (passthrough or Base64+XOR decoded), or null if
// the body is not a manifest.
function decodeManifest(bytes, key) {
  const text = bytes
    .toString("utf8")
    .replace(/^\uFEFF/, "")
    .trim();
  if (text.startsWith("#EXTM3U")) return text;
  if (!key) return null;
  try {
    const keyBytes = Buffer.from(key, "base64");
    if (!keyBytes.length) return null;
    const payload = Buffer.from(text, "base64");
    const out = Buffer.alloc(payload.length);
    for (let i = 0; i < payload.length; i++) {
      out[i] = payload[i] ^ keyBytes[i % keyBytes.length];
    }
    const decoded = out.toString("utf8").trim();
    return decoded.startsWith("#EXTM3U") ? decoded : null;
  } catch {
    return null;
  }
}

function unwrapImageSegment(body) {
  let offset = 0;
  let needsXor = false;

  const isWebp =
    body.length > 12 &&
    body[0] === 0x52 &&
    body[1] === 0x49 &&
    body[2] === 0x46 &&
    body[3] === 0x46 &&
    body[8] === 0x57 &&
    body[9] === 0x45 &&
    body[10] === 0x42 &&
    body[11] === 0x50;

  const isPng =
    body.length > 8 &&
    body[0] === 0x89 &&
    body[1] === 0x50 &&
    body[2] === 0x4e &&
    body[3] === 0x47 &&
    body[4] === 0x0d &&
    body[5] === 0x0a &&
    body[6] === 0x1a &&
    body[7] === 0x0a;

  if (isWebp) {
    offset = 12;
    needsXor = body[offset] !== 0x47;
  } else if (isPng) {
    offset = 8;
    needsXor = body[offset] !== 0x47;
  }

  if (!offset) return body;

  const stripped = Buffer.from(body.subarray(offset));
  if (!needsXor) return stripped;

  // Only accept the XOR layer when it actually reveals media magic; otherwise
  // the payload is likely AES ciphertext (or another encoding) and XORing it
  // would corrupt bytes the player still needs to decrypt.
  const xored = Buffer.from(stripped);
  for (let i = 0; i < xored.length; i++) {
    xored[i] ^= IMAGE_XOR_KEY[i % IMAGE_XOR_KEY.length];
  }
  const looksLikeMedia =
    xored[0] === 0x47 ||
    (xored.length > 8 && xored.subarray(4, 8).toString() === "ftyp");
  return looksLikeMedia ? xored : stripped;
}

function binaryContentType(bytes, upstreamType) {
  if (
    bytes.length > 8 &&
    bytes[4] === 0x66 &&
    bytes[5] === 0x74 &&
    bytes[6] === 0x79 &&
    bytes[7] === 0x70
  )
    return "video/mp4";
  if (bytes[0] === 0x47) return "video/mp2t";
  // FlixCloud labels media segments as images; don't propagate a fake image
  // content-type to the player.
  if (upstreamType?.startsWith("image/")) return "video/mp2t";
  return upstreamType ?? "application/octet-stream";
}

// Point every URI (variant/segment lines and URI="..." tag attributes such as
// EXT-X-KEY, EXT-X-MAP, EXT-X-MEDIA) back through the fetch route.
function rewriteManifest(text, manifestUrl, key, origin) {
  const wrap = (raw) => {
    const abs = new URL(raw, manifestUrl).href;
    let out = `${origin}/proxy/reanime/fetch?url=${encodeURIComponent(abs)}`;
    if (key) out += `&key=${encodeURIComponent(key)}`;
    return out;
  };
  return text
    .split(/\r?\n/)
    .map((line) => {
      const trimmed = line.trim();
      if (!trimmed) return line;
      if (trimmed.startsWith("#"))
        return line.replace(/URI="([^"]+)"/g, (_, raw) => `URI="${wrap(raw)}"`);
      return wrap(trimmed);
    })
    .join("\n");
}

async function fetchUpstream(target) {
  let lastError;
  // Vault CDNs occasionally drop connections mid-transfer; retry once on
  // network-level failures (not on HTTP error responses).
  for (let attempt = 0; attempt < 2; attempt++) {
    try {
      const res = await fetch(target, {
        headers: FLIX_HEADERS,
        redirect: "follow",
        signal: AbortSignal.timeout(UPSTREAM_TIMEOUT_MS),
      });
      if (!res.ok)
        throw Object.assign(new Error(`Upstream HTTP ${res.status}`), {
          status: 502,
        });
      return {
        bytes: Buffer.from(await res.arrayBuffer()),
        contentType: res.headers.get("content-type"),
      };
    } catch (e) {
      if (e.status) throw e;
      lastError = e;
    }
  }
  throw Object.assign(
    new Error(`Upstream fetch failed: ${lastError?.message ?? "unknown"}`),
    { status: 502 },
  );
}

async function serveResource(
  request,
  target,
  key,
  { expectManifest = false } = {},
) {
  const { bytes, contentType } = await fetchUpstream(target);
  const origin = new URL(request.url).origin;

  const manifest = decodeManifest(bytes, key);
  if (manifest !== null) {
    return new Response(rewriteManifest(manifest, target, key, origin), {
      headers: {
        "Content-Type": "application/vnd.apple.mpegurl",
        "Access-Control-Allow-Origin": "*",
        "Cache-Control": "no-store",
      },
    });
  }
  if (expectManifest)
    throw Object.assign(new Error("FlixCloud manifest decode failed"), {
      status: 502,
    });

  const segment = unwrapImageSegment(bytes);
  return new Response(segment, {
    headers: {
      "Content-Type": binaryContentType(segment, contentType),
      "Access-Control-Allow-Origin": "*",
      "Cache-Control": "public, max-age=3600",
    },
  });
}

async function resolveWatch(request, id, audio, ep) {
  const cacheKey = `${id}:${audio}:${ep}`;
  const hit = resolvedCache.get(cacheKey);
  if (hit && Date.now() - hit.at < RESOLVE_TTL_MS) return hit.data;

  const u = new URL(request.url);
  u.pathname = `/watch/${id}/${audio}/${ep}`;
  u.search = "";
  const res = await reanimeHandler.fetch(
    new Request(u.toString(), { method: "GET", headers: { "User-Agent": UA } }),
  );
  const data = await res.json().catch(() => null);
  if (!res.ok || !data) {
    throw Object.assign(
      new Error(data?.error ?? `reanime watch HTTP ${res.status}`),
      { status: res.status || 502 },
    );
  }
  resolvedCache.set(cacheKey, { at: Date.now(), data });
  return data;
}

export async function handleReanimeProxy(request, { id, audio, ep, server }) {
  let data;
  try {
    data = await resolveWatch(request, id, audio, ep);
  } catch (e) {
    return proxyJson({ error: e.message }, e.status ?? 502);
  }

  const streams = data.streams ?? [];
  if (!streams.length) {
    return proxyJson(
      {
        error: "No playable streams resolved",
        failedServers: data.failedServers ?? [],
      },
      502,
    );
  }
  const pick = server
    ? streams.find(
        (s) => String(s.server).toLowerCase() === server.toLowerCase(),
      )
    : streams[0];
  if (!pick) {
    return proxyJson(
      {
        error: `Server "${server}" not available`,
        available: streams.map((s) => s.server),
      },
      404,
    );
  }

  try {
    return await serveResource(
      request,
      pick.url,
      pick.playlist_key ?? pick.key,
      { expectManifest: true },
    );
  } catch (e) {
    return proxyJson(
      { error: e.message, server: pick.server },
      e.status ?? 502,
    );
  }
}

export async function handleReanimeProxyFetch(request) {
  const url = new URL(request.url);
  const target = url.searchParams.get("url");
  const key = url.searchParams.get("key");
  if (!target) return proxyJson({ error: "Missing url parameter" }, 400);

  let parsed;
  try {
    parsed = new URL(target);
  } catch {
    return proxyJson({ error: "Invalid url parameter" }, 400);
  }
  if (
    !/^https?:$/.test(parsed.protocol) ||
    !(
      ALLOWED_HOST.test(parsed.hostname) || VAULT_CDN_HOST.test(parsed.hostname)
    )
  ) {
    return proxyJson({ error: "Host not allowed" }, 403);
  }

  try {
    return await serveResource(request, parsed.href, key, {
      expectManifest: /\.m3u8$/i.test(parsed.pathname),
    });
  } catch (e) {
    return proxyJson({ error: e.message }, e.status ?? 502);
  }
}
