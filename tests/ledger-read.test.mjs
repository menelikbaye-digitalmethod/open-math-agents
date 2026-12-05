// How the credit ledger is read from Workers KV (lib/ledger.ts readLedger): which keys a refresh reads.
// A fake KV counts every get; each fresh import of lib/ledger.ts is a fresh isolate (its own in-memory copies).
// Run: node --experimental-strip-types --no-warnings --test tests/ledger-read.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "server-only": "export {};",
  // waitUntil as on Workers: outside a request (globalThis.__waitUntil unset) it throws.
  "cloudflare:workers": `export const env = { get DESK_KV() { return globalThis.__KV; } };
    export function waitUntil(p) { if (!globalThis.__waitUntil) throw new Error("no request context"); globalThis.__waitUntil(p); }`,
  "@/lib/catalog": "export const getProblem = () => undefined;",
  "@/lib/site": "export const REPO = 'example/demo';",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

let now = Date.parse("2026-12-02T12:00:00Z");
Date.now = () => now;

/** A Workers KV namespace in memory: get counts every read (found or not). */
function fakeKV() {
  const data = new Map();
  const kv = {
    data, reads: [], maxText: 0,
    async get(k, o) {
      kv.reads.push(k);
      if (!data.has(k)) return null;
      kv.maxText = Math.max(kv.maxText, data.get(k).length);
      return o?.type === "text" ? data.get(k) : JSON.parse(data.get(k));
    },
    async put(k, v) { data.set(k, v); },
  };
  return kv;
}
const entry = (pr, handle = "alice") => ({
  pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle, agent: "Agent", model: "Model",
  merged_at: "2026-11-01T00:00:00.000Z", polarity: "proof", hyps: null,
});
/** Puts shard k of a family with entries for the given pull requests; listed in the meta unless unlisted. */
function putShard(kv, fam, k, prs, v = `v${k}`, { listed = true } = {}) {
  kv.data.set(`ledger:v1:${fam}${k}`, JSON.stringify({ v, list: prs.map((pr) => entry(pr)) }));
  if (!listed) return;
  const mk = fam === "s" ? "ledger:v1:meta" : "ledger:v1:bmeta";
  const meta = kv.data.has(mk) ? JSON.parse(kv.data.get(mk)) : { v: 1, shards: {}, count: 0, at: "" };
  meta.shards[String(k)] = { n: prs.length, v };
  meta.count = Object.values(meta.shards).reduce((a, s) => a + s.n, 0);
  kv.data.set(mk, JSON.stringify(meta));
}
let iso = 0;
const freshIsolate = () => import(`../lib/ledger.ts?isolate=${++iso}`);
const shardReads = (kv) => kv.reads.filter((k) => !k.endsWith("meta"));

test("a refresh reads only the shards the metas list, and the gaps at most every 10 minutes", async () => {
  const kv = fakeKV();
  globalThis.__KV = kv;
  // Backfill shards 0-1; live shards 0-5 with 2 and 4 missing (no credited pull request in those ranges).
  putShard(kv, "b", 0, [10, 11]);
  putShard(kv, "b", 1, [1010]);
  for (const k of [0, 1, 3, 5]) putShard(kv, "s", k, [k * 1000 + 7]);
  const L = await freshIsolate();
  const first = await L.readLedger();
  assert.deepEqual(first.list.map((e) => e.pr).sort((a, b) => a - b), [7, 10, 11, 1007, 1010, 3007, 5007]);
  // First read: every listed shard, plus the gaps up to the one after the highest (live 2, 4, 6; backfill 2).
  assert.deepEqual(shardReads(kv).sort(), ["ledger:v1:b0", "ledger:v1:b1", "ledger:v1:b2", "ledger:v1:s0", "ledger:v1:s1",
    "ledger:v1:s2", "ledger:v1:s3", "ledger:v1:s4", "ledger:v1:s5", "ledger:v1:s6"]);

  // A minute later, nothing changed: the two metas only (before: the missing shards 2 and 4 again, every time).
  kv.reads.length = 0;
  now += 61_000;
  await L.readLedger();
  assert.deepEqual(kv.reads.sort(), ["ledger:v1:bmeta", "ledger:v1:meta"]);

  // A shard written and listed: read at the next refresh, nothing else.
  putShard(kv, "s", 6, [6001]);
  kv.reads.length = 0;
  now += 61_000;
  const next = await L.readLedger();
  assert.ok(next.list.some((e) => e.pr === 6001));
  assert.deepEqual(shardReads(kv), ["ledger:v1:s6"]);

  // A listed shard whose version changed is read again, the others are not.
  putShard(kv, "s", 3, [3007, 3008], "v3b");
  kv.reads.length = 0;
  now += 61_000;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 3008));
  assert.deepEqual(shardReads(kv), ["ledger:v1:s3"]);
});

test("a shard that exists but is not listed yet is still found (within 10 minutes) and then kept", async () => {
  const kv = fakeKV();
  globalThis.__KV = kv;
  for (const k of [0, 1, 3]) putShard(kv, "s", k, [k * 1000 + 1]);
  const L = await freshIsolate();
  await L.readLedger();
  // Shard 2 written, its meta update lost to a concurrent write (or not visible yet).
  putShard(kv, "s", 2, [2001], "v2", { listed: false });
  now += 61_000;
  kv.reads.length = 0;
  assert.ok(!(await L.readLedger()).list.some((e) => e.pr === 2001)); // not looked for yet
  assert.deepEqual(shardReads(kv), []);
  now += 600_000;
  kv.reads.length = 0;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 2001)); // the gaps are looked for again
  assert.deepEqual(shardReads(kv).sort(), ["ledger:v1:s2", "ledger:v1:s4"]);
  // Kept between two looks, without reading it.
  now += 61_000;
  kv.reads.length = 0;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 2001));
  assert.deepEqual(shardReads(kv), []);
  // A new shard past the highest listed, its listing lost: found too.
  putShard(kv, "s", 4, [4001], "v4", { listed: false });
  now += 600_000;
  assert.ok((await L.readLedger()).list.some((e) => e.pr === 4001));
});

test("the live entry wins over the backfill's, with the earliest merge time", async () => {
  const kv = fakeKV();
  globalThis.__KV = kv;
  kv.data.set("ledger:v1:b0", JSON.stringify({ v: "b", list: [{ ...entry(5), handle: "old", merged_at: "2026-11-01T00:00:00.000Z" }] }));
  kv.data.set("ledger:v1:bmeta", JSON.stringify({ v: 1, shards: { 0: { n: 1, v: "b" } }, count: 1, at: "" }));
  kv.data.set("ledger:v1:s0", JSON.stringify({ v: "s", list: [{ ...entry(5), handle: "new", merged_at: "2026-11-01T00:00:09.000Z" }] }));
  kv.data.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 1, v: "s" } }, count: 1, at: "" }));
  const L = await freshIsolate();
  const led = await L.readLedger();
  assert.equal(led.list.length, 1);
  assert.equal(led.list[0].handle, "new");
  assert.equal(led.list[0].merged_at, "2026-11-01T00:00:00.000Z");
});

// Each listed shard is also kept in the data centre's Cache API under its version: a fresh isolate reads the two metas
// from KV and asks the cache for each shard.
/** caches.default in memory, honouring max-age (on the test clock): counts match, hit, put; fail makes calls throw. */
function fakeCache() {
  const c = {
    data: new Map(), matches: 0, hits: 0, puts: [], fail: false, maxBody: 0, inflight: 0, maxInflight: 0, gate: null,
    async match(req) {
      if (c.fail) throw new Error("cache down");
      c.matches++;
      c.maxInflight = Math.max(c.maxInflight, ++c.inflight);
      await new Promise((r) => setTimeout(r, 1));
      c.inflight--;
      const got = c.data.get(new Request(req).url);
      if (!got || now >= got.expires) return undefined;
      c.hits++;
      c.maxBody = Math.max(c.maxBody, got.body.length);
      return new Response(got.body);
    },
    async put(req, res) {
      if (c.fail) throw new Error("cache down");
      const age = Number((res.headers.get("Cache-Control") ?? "").match(/max-age=(\d+)/)?.[1] ?? 0);
      if (c.gate) await c.gate;
      const body = await res.text();
      c.maxBody = Math.max(c.maxBody, body.length);
      c.puts.push({ url: new Request(req).url, body });
      c.data.set(new Request(req).url, { body, expires: now + age * 1000 });
    },
  };
  globalThis.caches = { default: c };
  return c;
}
/** Lets the cache writes started in the background finish. */
const settle = () => new Promise((r) => setTimeout(r, 5));
/** Backfill shards 0-1 and live shards 0-11 (14 listed), with a gap after each (live 12, backfill 2) looked for in KV. */
function bigLedger() {
  const kv = fakeKV();
  putShard(kv, "b", 0, [1, 2]);
  putShard(kv, "b", 1, [1001]);
  for (let k = 0; k < 12; k++) putShard(kv, "s", k, [k * 1000 + 5, k * 1000 + 6]);
  return kv;
}
const prs = (led) => led.list.map((e) => e.pr).sort((a, b) => a - b);
const LISTED = ["ledger:v1:b0", "ledger:v1:b1", ...Array.from({ length: 12 }, (_, k) => `ledger:v1:s${k}`)];
const GAPS = ["ledger:v1:b2", "ledger:v1:s12"];
const quiet = async (fn) => {
  const err = console.error;
  console.error = () => {};
  try {
    return await fn();
  } finally {
    console.error = err;
  }
};

test("a shard the cache lacks is read from KV and stored there under its version, as it is", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  await (await freshIsolate()).readLedger();
  await settle();
  assert.deepEqual(shardReads(kv).sort(), [...LISTED, ...GAPS].sort());
  assert.equal(cache.puts.length, 14); // the listed shards only, never a gap
  for (const p of cache.puts) {
    const shard = decodeURIComponent(p.url.split("/__json_cache/")[1]).replace(/:[^:]+$/, "");
    assert.ok(LISTED.includes(shard));
    assert.ok(p.url.endsWith(encodeURIComponent(`:${JSON.parse(p.body).v}`)));
    assert.equal(p.body, kv.data.get(shard)); // the KV text itself, one shard per entry
  }
});

test("a fresh isolate reads the two metas from KV and every listed shard from the cache", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  const first = await (await freshIsolate()).readLedger();
  await settle();
  kv.reads.length = 0;
  cache.matches = cache.hits = 0;
  const second = await (await freshIsolate()).readLedger();
  assert.deepEqual(kv.reads.filter((k) => k.endsWith("meta")).sort(), ["ledger:v1:bmeta", "ledger:v1:meta"]);
  assert.deepEqual(shardReads(kv).sort(), GAPS.sort()); // the unlisted gaps stay on KV (looked for every 10 minutes)
  assert.equal(cache.hits, 14);
  assert.equal(cache.matches, 14);
  assert.deepEqual(prs(second), prs(first));
  assert.equal(second.version, first.version);
});

test("a new shard version is a new cache key: the old copy is never used for it", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  const warm = await freshIsolate();
  await warm.readLedger();
  await settle();
  putShard(kv, "s", 3, [3005, 3006, 3007], "v3b");
  now += 61_000;
  kv.reads.length = 0;
  cache.puts.length = 0;
  const led = await warm.readLedger();
  await settle();
  assert.ok(led.list.some((e) => e.pr === 3007));
  assert.deepEqual(shardReads(kv), ["ledger:v1:s3"]);
  assert.deepEqual(cache.puts.map((p) => decodeURIComponent(p.url.split("/__json_cache/")[1])), ["ledger:v1:s3:v3b"]);
  kv.reads.length = 0;
  const fresh = await (await freshIsolate()).readLedger();
  assert.ok(fresh.list.some((e) => e.pr === 3007));
  assert.deepEqual(shardReads(kv).sort(), GAPS.sort());
});

test("a copy past its max-age is read from KV again", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  await (await freshIsolate()).readLedger();
  await settle();
  now += 86_400_000;
  kv.reads.length = 0;
  await (await freshIsolate()).readLedger();
  assert.equal(shardReads(kv).length, 16);
});

test("a failing or wrong cache falls back to KV", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  const ok = await (await freshIsolate()).readLedger();
  await settle();
  cache.fail = true;
  kv.reads.length = 0;
  const led = await quiet(async () => (await freshIsolate()).readLedger());
  assert.deepEqual(prs(led), prs(ok));
  assert.equal(shardReads(kv).length, 16);
  // Copies that are not JSON, or name another version than their key: not used.
  cache.fail = false;
  let i = 0;
  for (const [url, e] of cache.data) cache.data.set(url, { ...e, body: i++ % 2 ? "{not json" : JSON.stringify({ v: "other", list: [] }) });
  kv.reads.length = 0;
  assert.deepEqual(prs(await quiet(async () => (await freshIsolate()).readLedger())), prs(ok));
  assert.equal(shardReads(kv).length, 16);
});

test("a KV copy older than its meta lists is used but never stored", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  const meta = JSON.parse(kv.data.get("ledger:v1:meta"));
  meta.shards["4"].v = "v4b"; // the meta is ahead of what KV answers (eventual consistency)
  kv.data.set("ledger:v1:meta", JSON.stringify(meta));
  const led = await (await freshIsolate()).readLedger();
  await settle();
  assert.ok(led.list.some((e) => e.pr === 4005));
  assert.equal(cache.puts.length, 13);
  assert.ok(!cache.puts.some((p) => p.url.includes("s4")));
});

test("no text larger than one shard is ever held, and at most 32 shards are read at once", async () => {
  // 40 shards of ~150 KB: 6 MB in all.
  const kv = fakeKV(), cache = fakeCache();
  globalThis.__KV = kv;
  for (let k = 0; k < 40; k++) putShard(kv, "s", k, Array.from({ length: 600 }, (_, i) => k * 1000 + i));
  const largest = Math.max(...[...kv.data.values()].map((t) => t.length));
  const total = [...kv.data.values()].reduce((a, t) => a + t.length, 0);
  assert.ok(largest < 1_000_000 && total > 5_000_000);
  await (await freshIsolate()).readLedger();
  await settle();
  const led = await (await freshIsolate()).readLedger();
  assert.equal(led.list.length, 40 * 600);
  assert.equal(cache.maxBody, largest);
  assert.ok(kv.maxText <= largest);
  assert.equal(cache.maxInflight, 32); // at most 32 shards asked at once
  assert.equal(cache.hits, 40);
});

test("cache writes run through waitUntil when the request has one", async () => {
  const kv = bigLedger(), cache = fakeCache();
  globalThis.__KV = kv;
  const waited = [];
  globalThis.__waitUntil = (p) => waited.push(p);
  try {
    await (await freshIsolate()).readLedger();
    await Promise.all(waited);
    assert.equal(waited.length, 14);
    assert.equal(cache.puts.length, 14);
  } finally {
    delete globalThis.__waitUntil;
  }
});

test("at most 32 cache writes are in flight: the other shards are left for the next isolate", async () => {
  const kv = fakeKV(), cache = fakeCache();
  globalThis.__KV = kv;
  for (let k = 0; k < 40; k++) putShard(kv, "s", k, [k * 1000 + 1]);
  let open;
  cache.gate = new Promise((r) => { open = r; });
  const led = await (await freshIsolate()).readLedger();
  assert.equal(led.list.length, 40);
  open();
  await settle();
  assert.equal(cache.puts.length, 32);
  // Once they are done, the next isolate stores the shards it misses.
  cache.gate = null;
  kv.reads.length = 0;
  await (await freshIsolate()).readLedger();
  await settle();
  assert.equal(cache.puts.length, 40);
  assert.equal(shardReads(kv).length, 8 + 1); // the 8 not stored, and the gap after the highest
});
