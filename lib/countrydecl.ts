/**
 * Countries declared by contributors themselves (/live/countries). GitHub has no nationality field: the location written
 * in a profile is all it shows, and most contributors leave it empty. A contributor can state the country they want to be
 * counted under, signed with an SSH key on their GitHub account like a submission (lib/submitcore.ts), so nobody can
 * declare for someone else. A declared country replaces the one read from the profile's location; "none" withdraws the
 * declaration (the location counts again). Only the code is kept, with the time of the signed manifest.
 *
 * The manifest (signed with `ssh-keygen -Y sign -n lefttosolve-country`; tools/oma.sh country does it):
 *   lefttosolve country v1
 *   handle <GitHub handle>
 *   country <ISO 3166-1 alpha-2 code, e.g. FR> | none
 *   time <ISO 8601 UTC, within 15 minutes of the site's clock>
 * A replayed manifest changes nothing: a declaration is stored only when its time is later than the stored one.
 * Tests: tests/rankings.test.mjs.
 */
import { HANDLE_RE, keyType, parseSshSig, sameBytes, verifySshSig, type KeyLookup, type SshSig } from "@/lib/submitcore";
import { COUNTRY_NAMES } from "@/lib/country";

export const COUNTRY_NAMESPACE = "lefttosolve-country";
export const COUNTRY_HEADER = "lefttosolve country v1";
const SKEW_MS = 15 * 60_000;
const MANIFEST_MAX = 400;

export type Declaration = { handle: string; code: string | null; time: string };

/** The manifest's fields, or an error code. */
export function parseCountryManifest(text: string): Declaration | { error: string } {
  if (text.length > MANIFEST_MAX) return { error: "bad_manifest" };
  const lines = text.replace(/\n$/, "").split("\n");
  if (lines.length !== 4 || lines[0] !== COUNTRY_HEADER) return { error: "bad_manifest" };
  const field = (line: string, name: string) => (line.startsWith(`${name} `) ? line.slice(name.length + 1).trim() : null);
  const handle = field(lines[1], "handle"), country = field(lines[2], "country"), time = field(lines[3], "time");
  if (!handle || !HANDLE_RE.test(handle)) return { error: "bad_handle" };
  if (!country) return { error: "bad_country" };
  const code = country.toLowerCase() === "none" ? null : country.toUpperCase();
  if (code !== null && !COUNTRY_NAMES[code]) return { error: "bad_country" };
  if (!time || !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(\.\d+)?Z$/.test(time) || Number.isNaN(Date.parse(time))) return { error: "bad_time" };
  return { handle, code, time: new Date(Date.parse(time)).toISOString() };
}

export type DeclareResult = { status: number; error?: string; hint?: string; handle?: string; country?: string | null };
const fail = (status: number, error: string, hint?: string): DeclareResult => ({ status, error, ...(hint ? { hint } : {}) });

/** Checks a signed declaration: the manifest, its time, the signature, and the key on the handle's GitHub account. */
export async function checkDeclaration(body: { manifest?: unknown; signature?: unknown }, keys: KeyLookup, now = new Date()): Promise<Declaration | DeclareResult> {
  if (typeof body.manifest !== "string" || typeof body.signature !== "string") return fail(400, "bad_request", "POST {manifest, signature}; GET /api/country describes the format");
  const d = parseCountryManifest(body.manifest);
  if ("error" in d) return fail(400, d.error, "GET /api/country describes the manifest");
  if (Math.abs(now.getTime() - Date.parse(d.time)) > SKEW_MS) return fail(400, "bad_time", "the manifest's time is more than 15 minutes from the site's clock");
  let sig: SshSig;
  try { sig = parseSshSig(body.signature); } catch { return fail(400, "bad_signature"); }
  if (sig.namespace !== COUNTRY_NAMESPACE) return fail(400, "bad_signature", `sign with -n ${COUNTRY_NAMESPACE}`);
  let kt: string;
  try { kt = keyType(sig.publicKey); } catch { return fail(400, "bad_signature"); }
  if (kt.startsWith("sk-") || sig.sigFormat.startsWith("sk-")) return fail(400, "unsupported_key_type", "sign with an Ed25519, ECDSA or RSA key on your GitHub account");
  if (!(await verifySshSig(sig, new TextEncoder().encode(body.manifest), COUNTRY_NAMESPACE))) return fail(401, "bad_signature");
  const known = await keys(d.handle, true);
  if (known === null) return fail(503, "keys_unavailable", "GitHub's key list could not be read; try again");
  if (!known.some((k) => sameBytes(k, sig.publicKey))) return fail(401, "key_not_on_github", `the signing key is not among https://github.com/${d.handle}.keys`);
  return d;
}

export type DeclD1 = {
  prepare(sql: string): { bind(...v: unknown[]): { run(): Promise<unknown>; all<T>(): Promise<{ results: T[] }> }; all<T>(): Promise<{ results: T[] }>; run(): Promise<unknown> };
};
const SCHEMA = "CREATE TABLE IF NOT EXISTS country_declared (handle TEXT PRIMARY KEY COLLATE NOCASE, code TEXT, at TEXT NOT NULL) WITHOUT ROWID";

/** The declarations, in the submissions database (D1: its writes run one at a time, so no declaration is lost). */
export function declarationStore(db: () => DeclD1 | null) {
  let ready = false;
  const init = async (d: DeclD1) => { if (!ready) { await d.prepare(SCHEMA).run(); ready = true; } };
  return {
    /** Stores it unless a later one is stored already. */
    async put(x: Declaration): Promise<boolean> {
      const d = db();
      if (!d) return false;
      await init(d);
      await d.prepare("INSERT INTO country_declared (handle, code, at) VALUES (?1, ?2, ?3) ON CONFLICT (handle) DO UPDATE SET code = excluded.code, at = excluded.at WHERE excluded.at > country_declared.at")
        .bind(x.handle.toLowerCase(), x.code, x.time).run();
      return true;
    },
    /** handle (lower case) -> declared code; withdrawn declarations (code null) are left out. Empty when unreadable. */
    async all(): Promise<Map<string, string>> {
      const d = db();
      if (!d) return new Map();
      try {
        await init(d);
        const { results } = await d.prepare("SELECT handle, code FROM country_declared WHERE code IS NOT NULL").all<{ handle: string; code: string }>();
        return new Map(results.filter((r) => COUNTRY_NAMES[r.code]).map((r) => [r.handle.toLowerCase(), r.code]));
      } catch {
        return new Map();
      }
    },
  };
}
