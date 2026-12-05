// A problem settled here is taken out of the catalogue (data/status_overrides.json "solved", listed on /status), so its
// kind is unknown where a proof of it is listed: lib/outcome.ts judges it by its statement review, not as a reduction step.
// Run: node --experimental-strip-types --no-warnings --test tests/outcome-settled.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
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
const { outcomeOf, outcomeCounts } = await import("../lib/outcome.ts");
const review = JSON.parse(readFileSync(new URL("../content/open_review.json", import.meta.url), "utf8"));
const overrides = JSON.parse(readFileSync(new URL("../data/status_overrides.json", import.meta.url), "utf8")).entries;

test("a problem settled here, out of the catalogue, with a confirmed review: an open problem solved", () => {
  const settled = overrides.filter((o) => o.status === "solved" && o.id in review.confirmed).map((o) => o.id);
  assert.ok(settled.includes("tarski-finite-basis-semigroups") && settled.includes("itp-entropy-region"));
  for (const id of settled) assert.equal(outcomeOf(undefined, id), "open", id);
  assert.equal(outcomeCounts([undefined, undefined], settled.slice(0, 2)).open, 2);
});

test("no kind and no review: still a reduction step; a known kind is unchanged", () => {
  assert.equal(outcomeOf(undefined, "Some.problem.R1.H2"), "step");
  assert.equal(outcomeOf(undefined), "step");
  assert.equal(outcomeOf("known", "tarski-finite-basis-semigroups"), "known");
  assert.equal(outcomeOf("warmup", "x"), "warmup");
  const flagged = Object.keys(review.flagged).find((id) => !(id in review.confirmed));
  if (flagged) assert.equal(outcomeOf(undefined, flagged), "misstated");
});
