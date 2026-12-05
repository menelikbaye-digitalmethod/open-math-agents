// The countries page's sources: towns and regions from GeoNames (lib/places.ts through lib/country.ts), profiles placed
// nowhere by an older table read again (lib/ghcountry.ts), and countries declared by contributors, signed with an SSH key
// on their GitHub account (lib/countrydecl.ts). No network.
// Run: node --experimental-strip-types --no-warnings --test tests/country.test.mjs   (Node 22.6+, ssh-keygen)
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const { countryOf, COUNTRY_TABLE_VERSION } = await import("../lib/country.ts");
const { countryStore, DOC_KEY, FAIL_RETRY } = await import("../lib/ghcountry.ts");
const { parseCountryManifest, checkDeclaration, declarationStore, COUNTRY_NAMESPACE } = await import("../lib/countrydecl.ts");
const { parseKeys } = await import("../lib/submitcore.ts");

test("location -> country: towns and regions from GeoNames, as a whole part", () => {
  const cases = {
    Rennes: "FR", "Rennes, Bretagne": "FR", Montpellier: "FR", Nice: "FR", Palaiseau: "FR", "Orsay": "FR", "Saclay": "FR",
    "75005 Paris": "FR", "Paris 75013": "FR", "Cergy 95000": "FR", "Gif-sur-Yvette": "FR", "Bretagne": "FR", "Brittany": "FR",
    "Île-de-France": "FR", "Bavaria": "DE", "Bayern": "DE", "Karlsruhe": "DE", "Odense": "DK", "Eindhoven": "NL",
    "Tsukuba": "JP", "Hefei": "CN", "Kanpur": "IN", "Waterloo, Ontario": "CA", "Texas": "US",
    // ambiguous, ordinary words, and places only inside other text stay unplaced
    Cambridge: null, Valencia: null, Georgia: null, Victoria: null, Remote: null, Earth: null, "Normal": null,
    "Somewhere nice": null, "Home": null,
  };
  for (const [loc, want] of Object.entries(cases)) assert.equal(countryOf(loc), want, loc);
  // the curated tables still come first
  assert.equal(countryOf("London, Ontario, Canada"), "CA");
  assert.equal(countryOf("Austin, TX"), "US");
  assert.equal(countryOf("Lyon, FR"), "FR");
});

function fakeKV(init) {
  const m = new Map(init ? [[DOC_KEY, JSON.stringify(init)]] : []);
  return { m, get: async (k) => (m.has(k) ? JSON.parse(m.get(k)) : null), put: async (k, v) => void m.set(k, v) };
}

test("profiles placed nowhere by an older table are read again; placed ones wait their week", async () => {
  const NOW = Date.parse("2026-12-04T12:00:00Z");
  const kv = fakeKV({ v: 1, run: 0, pausedUntil: 0, users: {
    "old-null": [NOW - 3_600_000, null, 0], placed: [NOW - 3_600_000, "US", 0], "new-null": [NOW - 3_600_000, null, 0, COUNTRY_TABLE_VERSION],
    failed: [NOW - 3_600_000, null, NOW - FAIL_RETRY / 2],
  } });
  const asked = [];
  const fetchFn = async (url) => {
    const h = decodeURIComponent(url.split("/users/")[1]);
    asked.push(h);
    return new Response(JSON.stringify({ location: "Rennes" }), { status: 200 });
  };
  const st = countryStore({ kv: () => kv, fetchFn, clock: () => NOW, batch: 10 });
  const r = await st.refresh(["old-null", "placed", "new-null", "failed"]);
  assert.equal(r.ran, true);
  assert.deepEqual(asked, ["old-null"]);
  const doc = JSON.parse(kv.m.get(DOC_KEY));
  assert.deepEqual(doc.users["old-null"], [NOW, "FR", 0, COUNTRY_TABLE_VERSION]);
  assert.equal(st.lookup(doc)("placed"), "US");
});

// --- declarations -----------------------------------------------------------------------------------------------------
const dir = mkdtempSync(join(tmpdir(), "oma-country-"));
function keygen(name) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", name, "-t", "ed25519", "-f", join(dir, name)]);
  return readFileSync(join(dir, `${name}.pub`), "utf8");
}
const PUB = keygen("me"), OTHER = keygen("other");
function sign(text, key = "me", ns = COUNTRY_NAMESPACE) {
  const f = join(dir, `m${Math.random().toString(36).slice(2)}`);
  writeFileSync(f, text);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", join(dir, key), "-n", ns, f]);
  return readFileSync(`${f}.sig`, "utf8");
}
const T = "2026-12-04T08:00:00Z", NOWD = new Date("2026-12-04T08:05:00Z");
const manifest = (handle = "alice", country = "FR", time = T) => `lefttosolve country v1\nhandle ${handle}\ncountry ${country}\ntime ${time}\n`;
const keys = (pub) => async () => parseKeys(pub);

test("declaration manifest: fields, codes and none", () => {
  assert.deepEqual(parseCountryManifest(manifest()), { handle: "alice", code: "FR", time: "2026-12-04T08:00:00.000Z" });
  assert.equal(parseCountryManifest(manifest("alice", "fr")).code, "FR");
  assert.equal(parseCountryManifest(manifest("alice", "none")).code, null);
  assert.equal(parseCountryManifest(manifest("alice", "ZZ")).error, "bad_country");
  assert.equal(parseCountryManifest(manifest("-bad")).error, "bad_handle");
  assert.equal(parseCountryManifest(manifest("alice", "FR", "yesterday")).error, "bad_time");
  assert.equal(parseCountryManifest("lefttosolve submission v1\nhandle alice\ncountry FR\ntime " + T).error, "bad_manifest");
});

test("declaration: signed by a key on the handle's GitHub account, in the right namespace, on time", async () => {
  const m = manifest();
  const ok = await checkDeclaration({ manifest: m, signature: sign(m) }, keys(PUB), NOWD);
  assert.deepEqual(ok, { handle: "alice", code: "FR", time: "2026-12-04T08:00:00.000Z" });
  assert.equal((await checkDeclaration({ manifest: m, signature: sign(m, "other") }, keys(PUB), NOWD)).error, "key_not_on_github");
  assert.equal((await checkDeclaration({ manifest: m, signature: sign(m, "me", "lefttosolve-submit") }, keys(PUB), NOWD)).error, "bad_signature");
  assert.equal((await checkDeclaration({ manifest: manifest("alice", "DE"), signature: sign(m) }, keys(PUB), NOWD)).error, "bad_signature");
  assert.equal((await checkDeclaration({ manifest: m, signature: sign(m) }, keys(PUB), new Date("2026-12-04T09:00:00Z"))).error, "bad_time");
  assert.equal((await checkDeclaration({ manifest: m, signature: sign(m) }, async () => null, NOWD)).error, "keys_unavailable");
  assert.equal((await checkDeclaration({ manifest: m }, keys(PUB), NOWD)).error, "bad_request");
  assert.ok(OTHER);
});

// A D1 stand-in for the two statements lib/countrydecl.ts runs.
function fakeD1() {
  const rows = new Map();
  const stmt = (sql, args = []) => ({
    bind: (...v) => stmt(sql, v),
    run: async () => {
      if (sql.startsWith("INSERT")) {
        const [h, code, at] = args, cur = rows.get(h);
        if (!cur || at > cur.at) rows.set(h, { handle: h, code, at });
      }
      return {};
    },
    all: async () => ({ results: [...rows.values()].filter((r) => r.code !== null) }),
  });
  return { rows, prepare: (sql) => stmt(sql) };
}

test("declarations store: a later one wins, a replayed older one changes nothing, none withdraws", async () => {
  const db = fakeD1();
  const st = declarationStore(() => db);
  await st.put({ handle: "Alice", code: "FR", time: "2026-12-04T08:00:00.000Z" });
  assert.deepEqual([...(await st.all())], [["alice", "FR"]]);
  await st.put({ handle: "alice", code: "DE", time: "2026-12-04T07:00:00.000Z" });
  assert.deepEqual([...(await st.all())], [["alice", "FR"]]);
  await st.put({ handle: "alice", code: null, time: "2026-12-04T09:00:00.000Z" });
  assert.deepEqual([...(await st.all())], []);
  assert.equal(await declarationStore(() => null).put({ handle: "a", code: "FR", time: T }), false);
  assert.deepEqual([...(await declarationStore(() => null).all())], []);
});
