/**
 * The country of each contributor, as they wrote it in the "location" field of their public GitHub profile (self-declared,
 * never verified; mapped offline by lib/country.ts). Only the country code is kept, never the text itself.
 *
 * Cost and limits: everything lives in ONE Workers KV value (DOC_KEY: handle -> [looked up at, code, last failure]), so a
 * page reads one key, never one per person. GitHub is asked rarely and never while a page waits: `refresh` runs in the
 * background (waitUntil), at most once per RUN_EVERY worldwide (the run time is in the value), for at most `batch`
 * handles, each looked up again after FRESH (7 days); a failed lookup is retried after FAIL_RETRY (1 hour). A rate-limit
 * answer (403/429) pauses every lookup until GitHub's reset time. One KV write per run. Handles in
 * content/country_optout.json are never looked up, and their entries are dropped. Tests: tests/rankings.test.mjs.
 */
import { countryOf, COUNTRY_TABLE_VERSION } from "@/lib/country";

export type CountryKV = {
  get(k: string, o: { type: "json"; cacheTtl?: number }): Promise<unknown>;
  put(k: string, v: string, o?: { expirationTtl?: number }): Promise<void>;
};
/** [when the profile was last read (0: never), country code or null, when the last lookup failed (0: never), the version
 * of the place tables that read it (lib/country.ts COUNTRY_TABLE_VERSION; absent: before version 1)] */
export type Entry = [number, string | null, number, number?];
export type CountryDoc = { v: 1; run: number; pausedUntil: number; users: Record<string, Entry> };
export const DOC_KEY = "ghcountry:v1";
const MIN = 60_000, HOUR = 60 * MIN, DAY = 24 * HOUR;
export const FRESH = 7 * DAY, FAIL_RETRY = HOUR, RUN_EVERY = 10 * MIN;
const MEM_MS = 5 * MIN;
const HANDLE_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const empty = (): CountryDoc => ({ v: 1, run: 0, pausedUntil: 0, users: {} });

export type RefreshResult = { ran: boolean; looked: number; paused: boolean; reason?: string };

export function countryStore(opts: { kv: () => CountryKV | null; fetchFn?: typeof fetch; clock?: () => number; token?: () => string; batch?: number; optout?: Set<string> }) {
  const fetchFn = opts.fetchFn ?? fetch, clock = opts.clock ?? Date.now, optout = opts.optout ?? new Set<string>();
  let mem: { at: number; doc: CountryDoc } | null = null;

  async function load(cacheTtl: number): Promise<CountryDoc> {
    try {
      const d = (await opts.kv()?.get(DOC_KEY, { type: "json", cacheTtl })) as CountryDoc | null;
      return d && d.v === 1 && d.users ? d : empty();
    } catch {
      return empty();
    }
  }

  /** The stored value (kept MEM_MS in this isolate). */
  async function read(): Promise<CountryDoc> {
    if (mem && clock() - mem.at < MEM_MS) return mem.doc;
    const doc = await load(300);
    mem = { at: clock(), doc };
    return doc;
  }

  /** code, null (no location we can place), or undefined (not looked up yet, or opted out). */
  const lookup = (doc: CountryDoc) => (handle: string): string | null | undefined => {
    const h = handle.toLowerCase();
    if (optout.has(h)) return undefined;
    const e = doc.users[h];
    return e && e[0] > 0 ? e[1] : undefined;
  };

  const due = (doc: CountryDoc, h: string, now: number) => {
    const e = doc.users[h];
    if (!e) return true;
    if (now - e[2] < FAIL_RETRY) return false;
    // placed nowhere by older tables: read again now that they know more towns and regions
    if (e[0] > 0 && e[1] === null && (e[3] ?? 0) < COUNTRY_TABLE_VERSION) return true;
    return e[0] === 0 || now - e[0] >= FRESH;
  };

  /** Looks up at most `batch` handles that are due (never looked up first, then the oldest) and stores the result. */
  async function refresh(handles: Iterable<string>): Promise<RefreshResult> {
    const store = opts.kv();
    if (!store) return { ran: false, looked: 0, paused: false, reason: "no_kv" };
    const now = clock();
    const doc = await load(60);
    if (doc.pausedUntil > now) return { ran: false, looked: 0, paused: true, reason: "paused" };
    if (now - doc.run < RUN_EVERY) return { ran: false, looked: 0, paused: false, reason: "recent" };
    const token = opts.token?.() ?? "";
    const batch = opts.batch ?? (token ? 60 : 8);
    const seen = new Set<string>();
    const todo: string[] = [];
    for (const raw of handles) {
      const h = raw.toLowerCase();
      if (seen.has(h) || !HANDLE_RE.test(h) || optout.has(h)) continue;
      seen.add(h);
      if (due(doc, h, now)) todo.push(h);
    }
    if (!todo.length) return { ran: false, looked: 0, paused: false, reason: "nothing_due" };
    todo.sort((a, b) => (doc.users[a]?.[0] ?? -1) - (doc.users[b]?.[0] ?? -1));
    const updates = new Map<string, Entry>();
    let pausedUntil = 0;
    const headers: Record<string, string> = { "User-Agent": "left-to-solve", Accept: "application/vnd.github+json" };
    if (token) headers.Authorization = `Bearer ${token}`;
    for (const h of todo.slice(0, batch)) {
      let r: Response | null = null;
      try {
        r = await fetchFn(`https://api.github.com/users/${encodeURIComponent(h)}`, { headers, signal: AbortSignal.timeout(5000) });
      } catch {
        r = null;
      }
      const prev = doc.users[h] ?? [0, null, 0];
      if (r && r.status === 200) {
        const j = (await r.json().catch(() => null)) as { location?: string | null } | null;
        if (j) { updates.set(h, [now, countryOf(j.location), 0, COUNTRY_TABLE_VERSION]); continue; }
      } else if (r && r.status === 404) {
        updates.set(h, [now, null, 0, COUNTRY_TABLE_VERSION]); // no such account (renamed or deleted): nothing stated
        continue;
      } else if (r && (r.status === 403 || r.status === 429) && (r.headers.get("x-ratelimit-remaining") === "0" || r.headers.get("retry-after") || r.status === 429)) {
        const reset = Number(r.headers.get("x-ratelimit-reset")) * 1000, after = Number(r.headers.get("retry-after")) * 1000;
        pausedUntil = reset > now ? Math.min(reset, now + DAY) : after > 0 ? now + after : now + HOUR;
        break;
      }
      updates.set(h, prev[3] === undefined ? [prev[0], prev[1], now] : [prev[0], prev[1], now, prev[3]]);
    }
    // Merge into the latest value (another data centre may have written since) and write once.
    const latest = await load(60);
    const out: CountryDoc = { v: 1, run: Math.max(now, latest.run), pausedUntil: Math.max(pausedUntil, latest.pausedUntil), users: { ...latest.users } };
    for (const [h, e] of updates) {
      const cur = out.users[h];
      if (!cur || e[0] >= cur[0]) out.users[h] = e;
    }
    for (const h of optout) delete out.users[h];
    try {
      await store.put(DOC_KEY, JSON.stringify(out), { expirationTtl: 60 * 86_400 });
    } catch {
      return { ran: true, looked: updates.size, paused: pausedUntil > 0, reason: "kv_write_failed" };
    }
    mem = { at: clock(), doc: out };
    return { ran: true, looked: updates.size, paused: pausedUntil > 0 };
  }

  return { read, lookup, refresh };
}
