// The labs and countries rankings (lib/rankcore.ts), the location -> country mapping (lib/country.ts) and the cached
// GitHub profile lookups (lib/ghcountry.ts) against a fake KV, a stubbed GitHub and a fake clock. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/rankings.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const { countryOf, countryName, COUNTRY_NAMES } = await import("../lib/country.ts");
const { labRanking, countryRanking } = await import("../lib/rankcore.ts");
const { countryStore, DOC_KEY, FRESH, FAIL_RETRY, RUN_EVERY } = await import("../lib/ghcountry.ts");

const NOW = Date.parse("2026-12-02T12:00:00Z");
const H = 3_600_000, D = 24 * H;
const iso = (t) => new Date(t).toISOString();

test("location -> country: the examples", () => {
  const cases = {
    "Paris, France": "FR", "Berlin": "DE", "SF Bay Area": "US", "Tokyo": "JP", "Earth": null, "": null, "🇫🇷": "FR",
    "Austin, TX": "US", "Lyon, FR": "FR", "Berlin, DE": "DE", "Wilmington, DE": "US", "Toronto, CA": "CA", "Atlanta, Georgia": "US",
    "Georgia": null, "Tbilisi, Georgia": "GE", "London, Ontario, Canada": "CA", "London, UK": "GB", "Remote": null, "the internet": null,
    "München, Deutschland": "DE", "Somewhere in France": "FR", "Indiana": "US", "Bengaluru, India": "IN", "São Paulo": "BR",
    "Zürich 🇨🇭": "CH", "北京": "CN", "Based in the USA": "US", "Seoul, South Korea": "KR", "New Mexico": "US", "Mexico City": "MX",
    "localhost": null, "127.0.0.1": null,
  };
  for (const [loc, want] of Object.entries(cases)) assert.equal(countryOf(loc), want, loc);
  assert.equal(countryOf(null), null);
  assert.equal(countryOf(undefined), null);
  assert.equal(countryName("FR"), "France");
  assert.equal(countryName(null), "Not stated");
  assert.equal(countryName("ZZ"), "Not stated");
});

// Fixture: kinds of each id, as outcomeOf would answer them.
const OUT = { o1: "open", o2: "open", o3: "open", p1: "pending", k1: "known", m1: "misstated", w1: "warmup" };
const outcome = (id) => OUT[id] ?? "step";
const s = (problem_id, handle, model, ageMs) => ({ problem_id, handle, model, created_at: iso(NOW - ageMs) });
const SOLVED = [
  s("o1", "alice", "claude-opus-4", 2 * H),
  s("o2", "alice", "Claude Sonnet", 3 * D),
  s("k1", "Alice", "claude-opus-4", 10 * D),
  s("x.R1.H1", "bob", "gpt-5", 1 * H),
  s("p1", "bob", "gpt-5", 2 * D),
  s("k1", "bob", "o3", 20 * D),
  s("m1", "carol", "gemini 3", 5 * H),
  s("w1", "carol", "gemini 3", 5 * H),
  s("o3", "dave", "gemini-2.5-pro", 40 * D),
  s("o3", "erin", "", 1 * H),
  s("k1", "frank", "unknown", 1 * H),
];

test("labs ranking: checked open problems first; steps, warm-ups and mis-stated versions are not problems solved", () => {
  const r = labRanking(SOLVED, outcome, NOW);
  assert.deepEqual(r.rows.map((x) => x.lab), ["Anthropic", "Google", "OpenAI"]);
  const [a, g, o] = r.rows;
  assert.deepEqual({ open: a.open, problems: a.problems, total: a.total, day: a.day, week: a.week, contributors: a.contributors },
    { open: 2, problems: 3, total: 3, day: 1, week: 2, contributors: 1 });
  assert.deepEqual(a.models, ["claude-opus-4", "claude sonnet"]);
  // Google: one checked open problem (dave), a mis-stated proof and a warm-up that count only as Lean proofs.
  assert.deepEqual({ open: g.open, problems: g.problems, total: g.total, misstated: g.misstated, warmup: g.warmup, day: g.day, contributors: g.contributors },
    { open: 1, problems: 1, total: 3, misstated: 1, warmup: 1, day: 2, contributors: 2 });
  // OpenAI: no checked open problem; the pending one is a problem proved in Lean, not an open problem solved.
  assert.deepEqual({ open: o.open, pending: o.pending, problems: o.problems, steps: o.steps, total: o.total, day: o.day, week: o.week },
    { open: 0, pending: 1, problems: 2, steps: 1, total: 3, day: 1, week: 2 });
  assert.equal(r.undeclared.total, 2);
  assert.equal(r.undeclared.open, 1);
  assert.deepEqual(r.undeclared.models, []);
  assert.ok(!r.rows.some((x) => x.lab === "Not declared"));
});

// People per country for the countries tests: one proof each, open problem o1 for the first of each country.
const people = (spec) => {
  const solved = [], where = {};
  let n = 0;
  for (const [code, count] of spec) for (let k = 0; k < count; k++) {
    const h = `p${n++}`;
    where[h] = code;
    solved.push(s(k === 0 ? "o1" : "k1", h, "x", H));
  }
  return { solved, where: (h) => where[h] };
};

test("countries ranking: aggregates per country, Not stated apart, unknown and opted-out contributors left out", () => {
  const { solved, where } = people([["FR", 3], ["US", 4], [null, 3], [undefined, 2], ["DE", 3]]);
  solved.push(s("o2", "p0", "x", H), s("w1", "p3", "x", H), s("k1", "frank", "x", H));
  const r = countryRanking(solved, outcome, where, COUNTRY_NAMES, new Set(["frank"]), NOW);
  assert.deepEqual(r.rows.map((x) => [x.code, x.name, x.contributors, x.open, x.problems, x.total]), [
    ["FR", "France", 3, 2, 4, 4],
    ["US", "United States", 4, 1, 4, 5],
    ["DE", "Germany", 3, 1, 3, 3],
  ]);
  assert.equal(r.other, null);
  assert.deepEqual([r.notStated.name, r.notStated.contributors, r.notStated.total, r.notStated.open, r.notStated.hidden], ["Not stated", 3, 3, 1, undefined]);
  assert.equal(r.unknownYet, 2);
  assert.equal(r.people, 15);
  assert.equal(r.optedOut, 1);
  // Nothing in the result names a person.
  assert.ok(!/"p\d|frank/i.test(JSON.stringify(r)));
});

test("countries ranking: countries under 3 contributors are folded into Other countries, never shown on their own", () => {
  const { solved, where } = people([["FR", 5], ["JP", 2], ["BR", 1], ["KE", 1], [null, 4]]);
  const r = countryRanking(solved, outcome, where, COUNTRY_NAMES, new Set(), NOW);
  assert.deepEqual(r.rows.map((x) => x.code), ["FR"]);
  assert.ok(r.rows.every((x) => x.contributors >= 3));
  assert.deepEqual([r.other.name, r.other.contributors, r.other.countries, r.other.open, r.other.total, r.other.hidden], ["Other countries", 4, 3, 3, 4, undefined]);
  assert.equal(r.notStated.name, "Not stated");
  assert.equal(r.notStated.contributors, 4);
  // The folded countries are not named anywhere in the result.
  assert.ok(!/JP|Japan|BR|Brazil|KE|Kenya/.test(JSON.stringify(r)));
});

test("countries ranking: Other countries under 3 joins Not stated; a group still under 3 is shown without numbers", () => {
  let { solved, where } = people([["FR", 3], ["JP", 1], ["BR", 1], [null, 2]]);
  let r = countryRanking(solved, outcome, where, COUNTRY_NAMES, new Set(), NOW);
  assert.equal(r.other, null);
  assert.deepEqual([r.notStated.name, r.notStated.contributors, r.notStated.hidden], ["Not stated or other countries", 4, undefined]);

  ({ solved, where } = people([["FR", 3], ["JP", 1], [null, 1]]));
  r = countryRanking(solved, outcome, where, COUNTRY_NAMES, new Set(), NOW);
  assert.equal(r.other, null);
  assert.equal(r.notStated.hidden, true);
  assert.deepEqual([r.notStated.contributors, r.notStated.open, r.notStated.problems, r.notStated.total, r.notStated.day], [0, 0, 0, 0, 0]);

  ({ solved, where } = people([["FR", 3], [null, 2]]));
  r = countryRanking(solved, outcome, where, COUNTRY_NAMES, new Set(), NOW);
  assert.deepEqual([r.notStated.name, r.notStated.hidden, r.notStated.total], ["Not stated", true, 0]);
  // Every group shown with numbers has at least 3 contributors.
  for (const g of [...r.rows, r.other, r.notStated].filter(Boolean)) assert.ok(g.hidden || g.contributors >= 3);
});

test("countries ranking: a code outside the table counts as Not stated", () => {
  const r = countryRanking([s("o1", "a", "x", H), s("o1", "b", "x", H), s("o1", "c", "x", H)], outcome, () => "ZZ", COUNTRY_NAMES, new Set(), NOW);
  assert.equal(r.rows.length, 0);
  assert.equal(r.notStated.contributors, 3);
});

function fakeKV() {
  const data = new Map();
  const kv = {
    data, gets: 0, puts: 0,
    async get(k) { kv.gets++; return data.has(k) ? JSON.parse(data.get(k)) : null; },
    async put(k, v) { kv.puts++; data.set(k, v); },
  };
  return kv;
}
/** A stubbed api.github.com: profiles by handle; `mode` switches to failures or rate limiting. */
function fakeGitHub(profiles) {
  const gh = {
    calls: [], mode: "ok",
    async fetch(url, init) {
      const h = decodeURIComponent(new URL(url).pathname.split("/").pop());
      gh.calls.push({ h, auth: init?.headers?.Authorization ?? null });
      if (gh.mode === "down") return new Response("oops", { status: 502 });
      if (gh.mode === "ratelimited") return new Response("{}", { status: 403, headers: { "x-ratelimit-remaining": "0", "x-ratelimit-reset": String(Math.floor((clock.now + 30 * 60_000) / 1000)) } });
      if (!(h in profiles)) return new Response("{}", { status: 404 });
      return new Response(JSON.stringify({ login: h, location: profiles[h] }), { status: 200 });
    },
  };
  return gh;
}
const clock = { now: NOW };

test("profile lookups: batched, one KV write per run, at most one run per 10 minutes, refreshed after 7 days", async () => {
  clock.now = NOW;
  const kv = fakeKV();
  const gh = fakeGitHub({ alice: "Paris, France", bob: "Austin, TX", carol: "Earth", dave: null });
  const st = countryStore({ kv: () => kv, fetchFn: gh.fetch, clock: () => clock.now, batch: 3 });
  const handles = ["alice", "Bob", "carol", "dave", "ghost", "alice", "not a handle!"];

  let r = await st.refresh(handles);
  assert.deepEqual([r.ran, r.looked], [true, 3]);
  assert.equal(kv.puts, 1);
  assert.deepEqual(gh.calls.map((c) => c.h), ["alice", "bob", "carol"]);
  assert.equal(gh.calls[0].auth, null);
  // Only codes are stored, never the location text.
  assert.ok(!/Paris|Austin|Earth/.test(kv.data.get(DOC_KEY)));

  // Within 10 minutes (any data centre): no lookup at all.
  clock.now += RUN_EVERY - 1000;
  r = await st.refresh(handles);
  assert.equal(r.reason, "recent");
  assert.equal(gh.calls.length, 3);

  clock.now += 2000;
  r = await st.refresh(handles);
  assert.deepEqual(gh.calls.slice(3).map((c) => c.h), ["dave", "ghost"]);
  assert.equal(kv.puts, 2);

  const doc = await st.read();
  const at = st.lookup(doc);
  assert.deepEqual(["alice", "BOB", "carol", "dave", "ghost", "nobody"].map(at), ["FR", "US", null, null, null, undefined]);

  // Everyone fresh: no lookup and no KV write.
  clock.now += RUN_EVERY;
  r = await st.refresh(handles);
  assert.equal(r.reason, "nothing_due");
  assert.equal(kv.puts, 2);
  assert.equal(gh.calls.length, 5);

  // A week later the oldest are read again.
  clock.now = NOW + FRESH + 1000;
  r = await st.refresh(handles);
  assert.deepEqual(gh.calls.slice(5).map((c) => c.h), ["alice", "bob", "carol"]);
});

test("profile lookups: a failure is retried after an hour, a rate limit pauses everything until GitHub's reset", async () => {
  clock.now = NOW;
  const kv = fakeKV();
  const gh = fakeGitHub({ alice: "Tokyo" });
  const st = countryStore({ kv: () => kv, fetchFn: gh.fetch, clock: () => clock.now, batch: 5 });

  gh.mode = "down";
  await st.refresh(["alice"]);
  assert.equal(gh.calls.length, 1);
  assert.equal(st.lookup(await st.read())("alice"), undefined);
  gh.mode = "ok";
  clock.now += RUN_EVERY;
  assert.equal((await st.refresh(["alice"])).reason, "nothing_due"); // failed 10 minutes ago: not yet
  clock.now = NOW + FAIL_RETRY;
  await st.refresh(["alice"]);
  assert.equal(gh.calls.length, 2);

  // Rate limited: the run stops at the first answer and nobody is asked until the reset (30 minutes here).
  clock.now += RUN_EVERY;
  gh.mode = "ratelimited";
  const r = await st.refresh(["bob", "carol", "dave"]);
  assert.equal(r.paused, true);
  assert.equal(gh.calls.length, 3);
  gh.mode = "ok";
  clock.now += 20 * 60_000;
  assert.equal((await st.refresh(["bob", "carol", "dave"])).reason, "paused");
  assert.equal(gh.calls.length, 3);
  clock.now += 11 * 60_000;
  await st.refresh(["bob", "carol", "dave"]);
  assert.equal(gh.calls.length, 6);
});

test("profile lookups: opted-out handles are never read and their entries are dropped; the token is sent when set", async () => {
  clock.now = NOW;
  const kv = fakeKV();
  kv.data.set(DOC_KEY, JSON.stringify({ v: 1, run: 0, pausedUntil: 0, users: { quiet: [NOW - D, "FR", 0] } }));
  const gh = fakeGitHub({ alice: "Berlin", quiet: "Paris" });
  const st = countryStore({ kv: () => kv, fetchFn: gh.fetch, clock: () => clock.now, optout: new Set(["quiet"]), token: () => "t0k" });
  await st.refresh(["Quiet", "alice"]);
  assert.deepEqual(gh.calls, [{ h: "alice", auth: "Bearer t0k" }]);
  const doc = JSON.parse(kv.data.get(DOC_KEY));
  assert.ok(!("quiet" in doc.users));
  assert.equal(st.lookup(doc)("quiet"), undefined);
});

test("profile lookups: a page read costs one KV get per 5 minutes per isolate, and never calls GitHub", async () => {
  clock.now = NOW;
  const kv = fakeKV();
  const gh = fakeGitHub({});
  const st = countryStore({ kv: () => kv, fetchFn: gh.fetch, clock: () => clock.now });
  for (let i = 0; i < 10; i++) await st.read();
  assert.equal(kv.gets, 1);
  clock.now += 5 * 60_000;
  await st.read();
  assert.equal(kv.gets, 2);
  assert.equal(gh.calls.length, 0);
  // No KV binding: nothing breaks, nothing is looked up.
  const none = countryStore({ kv: () => null, fetchFn: gh.fetch, clock: () => clock.now });
  assert.deepEqual(await none.refresh(["alice"]), { ran: false, looked: 0, paused: false, reason: "no_kv" });
  assert.deepEqual((await none.read()).users, {});
});
