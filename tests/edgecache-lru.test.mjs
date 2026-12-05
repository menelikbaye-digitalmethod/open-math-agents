// The isolate's own copies of cachedJSON values (lib/edgecache.ts): least recently used out first, bounded by count and
// size, large shared values (the merged solved list, the stats) never pushed out by per-problem keys; ttl unchanged.
// Each test imports a fresh copy of the module (a fresh isolate).
// Run: node --experimental-strip-types --no-warnings --test tests/edgecache-lru.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (specifier === "cloudflare:workers") return { url: "stub:cloudflare-workers", shortCircuit: true, format: "module" };
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url === "stub:cloudflare-workers") return { format: "module", source: "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }", shortCircuit: true };
    return next(url, context);
  },
});

let now = Date.parse("2026-12-02T12:00:00Z");
Date.now = () => now;
let iso = 0;
const computed = new Map();
/** A fresh isolate: get(key, chars, ttl, opts) is cachedJSON of a value of about `chars` characters of `pad`. */
async function isolate() {
  const { cachedJSON } = await import(`../lib/edgecache.ts?isolate=${++iso}`);
  const tag = iso;
  const get = (key, chars = 10, ttl = 300, opts = {}, pad = "x") => cachedJSON(key, ttl, async () => {
    computed.set(`${tag}:${key}`, (computed.get(`${tag}:${key}`) ?? 0) + 1);
    return { key, by: tag, pad: pad.repeat(chars) };
  }, opts);
  return { get, tag, runs: (key) => computed.get(`${tag}:${key}`) ?? 0 };
}

test("large shared values survive 1000 small-key inserts", async () => {
  const { get, runs } = await isolate();
  await get("ledger-merged-solved", 2_000_000);
  await get("ledger-merged-stats", 400_000);
  for (let i = 0; i < 1000; i++) await get(`problem?P${i}&&20`);
  await get("ledger-merged-solved", 2_000_000);
  await get("ledger-merged-stats", 400_000);
  assert.equal(runs("ledger-merged-solved"), 1);
  assert.equal(runs("ledger-merged-stats"), 1);
  // The 500 most recent small keys are kept, the older ones are not.
  await get("problem?P999&&20");
  assert.equal(runs("problem?P999&&20"), 1);
  await get("problem?P0&&20");
  assert.equal(runs("problem?P0&&20"), 2);
});

test("the least recently used small key goes first, not every key", async () => {
  const { get, runs } = await isolate();
  for (let i = 0; i < 500; i++) await get(`lru:${i}`);
  await get("lru:0"); // used again: now the most recent
  await get("lru:500"); // one over: the least recently used (lru:1) goes
  for (const k of ["lru:0", "lru:2", "lru:499"]) {
    await get(k);
    assert.equal(runs(k), 1);
  }
  await get("lru:1");
  assert.equal(runs("lru:1"), 2);
});

test("each pool is bounded by size: 8M characters for small values, 48M for large ones", async () => {
  const { get, runs } = await isolate();
  // 100 values of ~200k characters (small pool): only the last ~39 fit.
  for (let i = 0; i < 100; i++) await get(`mid:${i}`, 200_000);
  await get("mid:99", 200_000);
  assert.equal(runs("mid:99"), 1);
  await get("mid:70", 200_000);
  assert.equal(runs("mid:70"), 1);
  await get("mid:50", 200_000); // within 16M, not within 8M
  assert.equal(runs("mid:50"), 2);
  await get("mid:0", 200_000);
  assert.equal(runs("mid:0"), 2);
  // Large pool: three values of 20M keep the two most recent.
  for (const k of ["big:a", "big:b", "big:c"]) await get(k, 20_000_000);
  await get("big:c", 20_000_000);
  await get("big:b", 20_000_000);
  assert.equal(runs("big:b"), 1);
  assert.equal(runs("big:c"), 1);
  await get("big:a", 20_000_000);
  assert.equal(runs("big:a"), 2);
});

test("the large pool keeps 8 keys at most", async () => {
  const { get, runs } = await isolate();
  for (let i = 0; i < 9; i++) await get(`lb:${i}`, 300_000);
  await get("lb:8", 300_000);
  await get("lb:1", 300_000);
  assert.equal(runs("lb:8"), 1);
  assert.equal(runs("lb:1"), 1);
  await get("lb:0", 300_000);
  assert.equal(runs("lb:0"), 2);
});

test("JSON with a character outside Latin-1 counts twice", async () => {
  const { get, runs } = await isolate();
  // Two values of 16M Latin-1 characters fit in 48M; the same with "€" count 32M each and do not.
  await get("latin:a", 16_000_000, 300, {}, "é");
  await get("latin:b", 16_000_000, 300, {}, "é");
  await get("latin:a", 16_000_000, 300, {}, "é");
  assert.equal(runs("latin:a"), 1);
  const two = await isolate();
  await two.get("wide:a", 16_000_000, 300, {}, "€");
  await two.get("wide:b", 16_000_000, 300, {}, "€");
  await two.get("wide:b", 16_000_000, 300, {}, "€");
  assert.equal(two.runs("wide:b"), 1);
  await two.get("wide:a", 16_000_000, 300, {}, "€");
  assert.equal(two.runs("wide:a"), 2);
});

test("a two-byte merged solved list (13.6M characters) and two-byte stats (2.2M) stay together", async () => {
  const { get, runs } = await isolate();
  for (let i = 0; i < 3; i++) {
    await get("ledger-merged-solved", 13_600_000, 300, {}, "€");
    await get("ledger-merged-stats", 2_200_000, 300, {}, "€");
    for (let j = 0; j < 600; j++) await get(`problem?Q${j}`);
  }
  assert.equal(runs("ledger-merged-solved"), 1);
  assert.equal(runs("ledger-merged-stats"), 1);
});

test("a key computed again replaces its old size, it does not add to it", async () => {
  const { get, runs } = await isolate();
  await get("keep", 1_000_000, 3600);
  for (let i = 0; i < 4; i++) {
    await get("again", 20_000_000, 60); // 21M in all, whatever the number of times
    now += 61_000;
  }
  assert.equal(runs("again"), 4);
  await get("keep", 1_000_000, 3600);
  assert.equal(runs("keep"), 1);
});

test("a value larger than its whole pool is kept alone", async () => {
  const { get, runs } = await isolate();
  await get("other", 1_000_000);
  await get("huge", 49_000_000);
  await get("huge", 49_000_000);
  assert.equal(runs("huge"), 1);
  await get("other", 1_000_000);
  assert.equal(runs("other"), 2);
});

test("ttl is unchanged: a copy is used until its ttl, then computed again", async () => {
  const { get, runs } = await isolate();
  await get("ttl:small", 10, 60);
  await get("ttl:large", 1_000_000, 300);
  now += 59_000;
  await get("ttl:small", 10, 60);
  assert.equal(runs("ttl:small"), 1);
  now += 2_000;
  await get("ttl:small", 10, 60);
  assert.equal(runs("ttl:small"), 2);
  now += 238_000; // 299 s after the large one
  await get("ttl:large", 1_000_000, 300);
  assert.equal(runs("ttl:large"), 1);
  now += 2_000;
  await get("ttl:large", 1_000_000, 300);
  assert.equal(runs("ttl:large"), 2);
});

/** caches.default in memory, honouring max-age on the test clock; records the urls matched. */
function fakeCache() {
  const store = new Map();
  const c = {
    matched: [],
    async match(req) {
      c.matched.push(new Request(req).url);
      const e = store.get(new Request(req).url);
      return e && now < e.expires ? new Response(e.body) : undefined;
    },
    async put(req, res) {
      const age = Number((res.headers.get("Cache-Control") ?? "").match(/max-age=(\d+)/)?.[1] ?? 0);
      store.set(new Request(req).url, { body: await res.text(), expires: now + age * 1000 });
    },
  };
  globalThis.caches = { default: c };
  return c;
}

test("a large value taken from the data centre's copy is kept as large in a fresh isolate", async () => {
  const cache = fakeCache();
  try {
    const one = await isolate();
    await one.get("colo:solved", 1_000_000); // stored in the data centre by this isolate
    const two = await isolate();
    const value = await two.get("colo:solved", 1_000_000);
    assert.equal(value.key, "colo:solved");
    assert.equal(two.runs("colo:solved"), 0);
    for (let i = 0; i < 1000; i++) await two.get(`colo:p${i}`);
    cache.matched.length = 0;
    await two.get("colo:solved", 1_000_000);
    assert.deepEqual(cache.matched, []); // its own copy: not even read from the data centre again
  } finally {
    delete globalThis.caches;
  }
});

test("the data centre keeps a copy ttl + keepFor seconds, for readers allowed a stale value", async () => {
  fakeCache();
  try {
    const one = await isolate();
    await one.get("colo:page", 10, 60, { keepFor: 600 });
    now += 120_000; // past ttl, within ttl + keepFor
    const two = await isolate();
    // The data centre's copy, served stale (and refreshed in the background).
    assert.equal((await two.get("colo:page", 10, 60, { staleFor: 600 })).by, one.tag);
    await new Promise((r) => setTimeout(r, 5));
    now += 700_000; // past ttl + keepFor of every copy: the data centre no longer has one
    const three = await isolate();
    assert.equal((await three.get("colo:page", 10, 60, { staleFor: 600 })).by, three.tag);
  } finally {
    delete globalThis.caches;
  }
});
