import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { getSolved } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { cachedJSON, inBackground } from "@/lib/edgecache";
import { labRanking, countryRanking, type LabRanking, type CountryRanking } from "@/lib/rankcore";
import { countryStore, type CountryKV } from "@/lib/ghcountry";
import { COUNTRY_NAMES } from "@/lib/country";
import { workerSecret } from "@/lib/supporters";
import { countryDeclarations } from "@/lib/countryenv";
import optoutList from "@/content/country_optout.json";

/**
 * The labs and countries rankings (/live, /live/labs, /labs, /live/countries). Both are computed from the merged solved
 * list the site already keeps (lib/db.ts getSolved: no extra ledger merge) and kept in the isolate and the data
 * centre's cache (lib/edgecache.ts cachedJSON): one computation per data centre per 5 minutes (labs) or 10 minutes
 * (countries), served stale while the next one runs in the background, so a render never waits for it.
 */
const outcome = (id: string) => outcomeOf(getProblem(id)?.kind, id);

export const getLabRanking = (): Promise<LabRanking> =>
  cachedJSON("rank-labs:v1", 300, async () => labRanking(await getSolved(), outcome), { staleFor: 1800 });

export const OPTOUT = new Set((optoutList as string[]).map((h) => String(h).toLowerCase()));
const store = countryStore({
  kv: () => { try { return (cfEnv as unknown as { DESK_KV?: CountryKV }).DESK_KV ?? null; } catch { return null; } },
  // Optional: a GitHub token with no scopes (5,000 lookups an hour instead of 60 per address, shared on Workers).
  token: () => workerSecret("GH_PROFILE_TOKEN"),
  optout: OPTOUT,
});

export const getCountryRanking = (): Promise<CountryRanking> =>
  cachedJSON("rank-countries:v1", 600, async () => {
    const [solved, doc, declared] = await Promise.all([getSolved(), store.read(), countryDeclarations.all()]);
    // Looks up a few profiles after the response (never while a page waits), at most once per 10 minutes worldwide;
    // contributors who declared their country (lib/countrydecl.ts) need no lookup.
    inBackground(store.refresh(solved.map((s) => s.handle).filter((h) => !declared.has(h.toLowerCase()))), "country refresh");
    const fromProfile = store.lookup(doc);
    // A declared country first, else the one read from the profile's location.
    return countryRanking(solved, outcome, (h) => declared.get(h.toLowerCase()) ?? fromProfile(h), COUNTRY_NAMES, OPTOUT, Date.now(), declared.size);
  }, { staleFor: 3600 });
