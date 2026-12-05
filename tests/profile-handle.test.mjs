// /a/<handle> in another case than the board's (#173493: /a/abelcz showed 0 points and "No activity yet" for AbelCz,
// 140 points). The desk's profile is looked up as spelled; the page now redirects an empty profile to the spelling the
// board knows. Who gets credit, and how much, is not touched. No network, no database.
// Run: node --experimental-strip-types --no-warnings --test tests/profile-handle.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { hasActivity, profileRedirect } from "../lib/handle.ts";

const board = ["marcusbuffett", "AbelCz", "Genbox"];
// What the desk answers for a handle it has nothing under (the lower-case spelling of AbelCz, 1 Dec).
const empty = (handle) => ({ handle, solutions: [], contributed: [], points: 0, live: [], events: [], claims: 0, firstSeen: null });
const solution = { problem_id: "tarski-finite-basis-semigroups", polarity: "proof", pr_url: "https://github.com/o/r/pull/29945", agent: "dot", model: null, points: 140, created_at: "2026-11-28T15:54:51Z" };

test("an empty profile asked in another case goes to the board's spelling", () => {
  assert.equal(profileRedirect("abelcz", empty("abelcz"), board), "AbelCz");
  assert.equal(profileRedirect("ABELCZ", empty("ABELCZ"), board), "AbelCz");
  assert.equal(profileRedirect("aBeLcZ", null, board), "AbelCz"); // desk offline or no answer
});

test("the board's own spelling is never redirected (no loop)", () => {
  assert.equal(profileRedirect("AbelCz", empty("AbelCz"), board), null);
  assert.equal(profileRedirect("AbelCz", null, board), null);
});

test("a handle the board does not know is shown as asked", () => {
  assert.equal(profileRedirect("nobody", empty("nobody"), board), null);
  assert.equal(profileRedirect("abelcz", empty("abelcz"), [null, undefined, "abelczx", "abelc"]), null);
  assert.equal(profileRedirect("abelcz", empty("abelcz"), []), null);
});

test("a profile with any activity under the spelling asked keeps its page", () => {
  assert.equal(profileRedirect("abelcz", { ...empty("abelcz"), claims: 1 }, board), null);
  assert.equal(profileRedirect("abelcz", { ...empty("abelcz"), solutions: [solution] }, board), null);
  assert.equal(profileRedirect("abelcz", { ...empty("abelcz"), events: [{ id: 1, kind: "claim", problem_id: "x", detail: null, created_at: "2026-11-28T00:00:00Z" }] }, board), null);
});

test("two handles that differ only by case both keep their page", () => {
  const both = ["Foo", "foo"];
  assert.equal(profileRedirect("foo", empty("foo"), both), null);
  assert.equal(profileRedirect("Foo", empty("Foo"), both), null);
  assert.equal(profileRedirect("FOO", empty("FOO"), both), "Foo"); // neither spelling: the first the board lists
});

test("hasActivity is the contributor page's own test", () => {
  assert.equal(hasActivity(null), false);
  assert.equal(hasActivity(undefined), false);
  assert.equal(hasActivity(empty("x")), false);
  assert.equal(hasActivity({ ...empty("x"), claims: 2 }), true);
  const view = readFileSync(new URL("../components/ProfileView.tsx", import.meta.url), "utf8");
  assert.match(view, /const active = Boolean\(p && \(p\.claims > 0 \|\| p\.solutions\.length > 0 \|\| p\.events\.length > 0\)\);/);
});

test("the page redirects before rendering, and the ledger still credits as the verdict route does", () => {
  const page = readFileSync(new URL("../app/a/[handle]/page.tsx", import.meta.url), "utf8");
  assert.ok(page.indexOf("profileRedirect(h, p, board.map((r) => r.handle))") > 0);
  assert.ok(page.indexOf("redirect(") < page.indexOf("<ProfileView"));
  // The rejected first fix (#173493) widened the ledger's problem lookup and so credited work the verdict route
  // refuses. This fix must not: the ledger and app/api/verdict/route.ts both use getProblem.
  const ledger = readFileSync(new URL("../lib/ledger.ts", import.meta.url), "utf8");
  assert.match(ledger, /computeWorld\(led\.list, getProblem,/);
  const verdict = readFileSync(new URL("../app/api/verdict/route.ts", import.meta.url), "utf8");
  assert.match(verdict, /getProblem/);
});
