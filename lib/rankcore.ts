/**
 * The rankings of /live, /live/labs, /labs and /live/countries, computed from the merged solved list (lib/db.ts
 * getSolved) in one pass. Pure: the caller passes `outcome`, what each problem or step id counts as (outcomeOf of
 * lib/outcome.ts), so an open problem counts as solved only once its statement is confirmed. Tests: tests/rankings.test.mjs.
 *
 * "Open problems solved" is outcome "open" only (statement checked against the original problem). "Problems proved in
 * Lean" adds the open problems whose statement is still being verified and the known results formalized: never the
 * reduction steps, the warm-ups or the proofs of mis-stated versions.
 */
import type { Outcome } from "@/lib/outcome";
import { labOf, LAB_ORDER, type Lab } from "@/lib/labs";

export type SolvedLite = { problem_id: string; handle: string; model?: string | null; created_at: string };
type Counts = { open: number; pending: number; misstated: number; known: number; warmup: number; steps: number; problems: number; total: number; day: number; week: number; contributors: number };
export type LabRow = Counts & { lab: Lab; models: string[] };
export type LabRanking = { at: number; rows: LabRow[]; undeclared: LabRow | null };
/** hidden: a group of fewer than MIN_GROUP contributors, shown without any number (all counts 0 here). */
export type CountryRow = Counts & { code: string | null; name: string; hidden?: boolean };
/** rows: countries with at least MIN_GROUP contributors. other: every smaller country together (`countries` of them).
 * notStated: no location we can place, plus the smaller countries when they are fewer than MIN_GROUP people together. */
export type CountryRanking = { at: number; rows: CountryRow[]; other: (CountryRow & { countries: number }) | null; notStated: CountryRow | null;
  unknownYet: number; people: number; optedOut: number; declared?: number };
/** No group shown with numbers has fewer contributors than this, so no total can be traced back to one or two people. */
export const MIN_GROUP = 3;

const DAY = 86_400_000;
type Acc = Counts & { owners: Set<string>; models: Map<string, number> };
const acc = (): Acc => ({ open: 0, pending: 0, misstated: 0, known: 0, warmup: 0, steps: 0, problems: 0, total: 0, day: 0, week: 0, contributors: 0, owners: new Set(), models: new Map() });

function add(a: Acc, o: Outcome, t: number, now: number, handle: string) {
  if (o === "open") a.open++;
  else if (o === "pending") a.pending++;
  else if (o === "misstated") a.misstated++;
  else if (o === "known") a.known++;
  else if (o === "warmup") a.warmup++;
  else a.steps++;
  if (o === "open" || o === "pending" || o === "known") a.problems++;
  a.total++;
  if (now - t < DAY) a.day++;
  if (now - t < 7 * DAY) a.week++;
  a.owners.add(handle);
}

const counts = (a: Acc): Counts => ({ open: a.open, pending: a.pending, misstated: a.misstated, known: a.known, warmup: a.warmup, steps: a.steps,
  problems: a.problems, total: a.total, day: a.day, week: a.week, contributors: a.owners.size });
/** Most checked open problems first, then most problems proved in Lean, then most Lean proofs. */
const byResults = (a: Counts, b: Counts) => b.open - a.open || b.problems - a.problems || b.total - a.total;

/** Results by the lab that made the model each pull request declared (lib/labs.ts labOf). */
export function labRanking(solved: SolvedLite[], outcome: (id: string) => Outcome, now = Date.now()): LabRanking {
  const by = new Map<Lab, Acc>();
  // A few hundred distinct model strings among tens of thousands of proofs: each is matched once.
  const labs = new Map<string, Lab>();
  for (const s of solved) {
    const key = s.model ?? "";
    let lab = labs.get(key);
    if (lab === undefined) labs.set(key, (lab = labOf(key)));
    let a = by.get(lab);
    if (!a) by.set(lab, (a = acc()));
    add(a, outcome(s.problem_id), Date.parse(s.created_at), now, s.handle.toLowerCase());
    if (key && lab !== "Not declared") a.models.set(key, (a.models.get(key) ?? 0) + 1);
  }
  // Model names as declared, counted together whatever their case or spacing.
  const top = (a: Acc) => {
    const n = new Map<string, number>();
    for (const [k, v] of a.models) { const m = k.trim().toLowerCase(); if (m) n.set(m, (n.get(m) ?? 0) + v); }
    return [...n.entries()].sort((x, y) => y[1] - x[1] || x[0].localeCompare(y[0])).slice(0, 3).map(([m]) => m);
  };
  const row = (lab: Lab, a: Acc): LabRow => ({ lab, ...counts(a), models: top(a) });
  const rows = [...by.entries()].filter(([lab]) => lab !== "Not declared").map(([lab, a]) => row(lab, a))
    .sort((a, b) => byResults(a, b) || LAB_ORDER.indexOf(a.lab) - LAB_ORDER.indexOf(b.lab));
  const nd = by.get("Not declared");
  return { at: now, rows, undeclared: nd ? row("Not declared", nd) : null };
}

/**
 * Results by the country each contributor wrote in their public GitHub profile (lib/ghcountry.ts). Each proof counts
 * for the contributor credited with it (its solver of record). `countryOf` answers a code, null ("Not stated": no
 * location, or none we can place) or undefined (not looked up yet); handles in `optout` are left out entirely.
 */
export function countryRanking(solved: SolvedLite[], outcome: (id: string) => Outcome, countryOf: (handle: string) => string | null | undefined,
  names: Record<string, string>, optout: Set<string>, now = Date.now(), declared = 0): CountryRanking {
  const by = new Map<string | null, Acc>();
  const people = new Set<string>(), unknown = new Set<string>(), opted = new Set<string>();
  for (const s of solved) {
    const h = s.handle.toLowerCase();
    if (optout.has(h)) { opted.add(h); continue; }
    people.add(h);
    const c = countryOf(h);
    if (c === undefined) { unknown.add(h); continue; }
    const code = c && names[c] ? c : null;
    let a = by.get(code);
    if (!a) by.set(code, (a = acc()));
    add(a, outcome(s.problem_id), Date.parse(s.created_at), now, h);
  }
  // Countries under MIN_GROUP contributors are folded into "Other countries"; if that group is itself under MIN_GROUP,
  // it goes into "Not stated"; a remaining group under MIN_GROUP is shown without numbers.
  const big: [string, Acc][] = [], small: Acc[] = [];
  for (const [code, a] of by) if (code !== null) (a.owners.size >= MIN_GROUP ? big.push([code, a]) : small.push(a));
  const rows: CountryRow[] = big.map(([code, a]) => ({ code, name: names[code], ...counts(a) }))
    .sort((a, b) => byResults(a, b) || b.contributors - a.contributors || a.name.localeCompare(b.name));
  let other: Acc | null = small.length ? small.reduce((x, y) => merge(x, y), acc()) : null;
  let ns = by.get(null) ?? null;
  let merged = false;
  if (other && other.owners.size < MIN_GROUP) { ns = merge(ns ?? acc(), other); other = null; merged = true; }
  const shown = (code: string | null, name: string, a: Acc): CountryRow =>
    a.owners.size >= MIN_GROUP ? { code, name, ...counts(a) } : { code, name, ...counts(acc()), hidden: true };
  return {
    at: now, rows,
    other: other ? { ...shown("other", "Other countries", other), countries: small.length } : null,
    notStated: ns ? shown(null, merged ? "Not stated or other countries" : "Not stated", ns) : null,
    unknownYet: unknown.size, people: people.size, optedOut: opted.size, declared,
  };
}

function merge(into: Acc, from: Acc): Acc {
  for (const k of ["open", "pending", "misstated", "known", "warmup", "steps", "problems", "total", "day", "week"] as const) into[k] += from[k];
  for (const h of from.owners) into.owners.add(h);
  return into;
}
