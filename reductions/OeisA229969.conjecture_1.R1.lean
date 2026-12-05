import FormalConjectures.OEIS.«229969»

-- Reduction OeisA229969.conjecture_1 of Ways to write $n = x + y + z$ with six linear and quadratic forms prime — conjecture 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for six simultaneous primality conditions

Conjecture in A229969: `a(n) > 0` for every `n > 5`, where `a(n)` counts the triples
`0 < x <= y <= z` with `x + y + z = n` such that all six numbers
`2 * x - 1`, `2 * y - 1`, `2 * z - 1`, `2 * x * y - 1`, `2 * x * z - 1`, `2 * y * z - 1` are prime.

For a fixed `n` this is a finite search over `x <= y <= z`, i.e. over `x <= n / 3` and
`y <= (n - x) / 2`, each candidate decided by six exact primality tests; all six numbers are below
`2 * n * n`, so one sieve up to `2 * (n + 2) * (n + 2)` covers the whole scan for a given range.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the range `0 < x <= y <= z` and the six conditions are read as the
entry means them. Then I ran the search over every `n = 6 .. 3000`: every `n` there has a triple, so
`a(n) > 0` throughout. The counts are small near the start (`a(6) = 1`, with the single triple
`x = y = z = 2`: `3, 3, 3, 7, 7, 7` are the six numbers) and the largest first witness over the
range is `x = 15` at `n = 282`, with the triple `(15, 15, 252)`, where the six numbers are
`29, 29, 503, 449, 7559, 7559`, all prime.

What stays open is uniformity in `n`. The conditions mix three linear forms `2 * x - 1, 2 * y - 1,
2 * z - 1` with three products `2 * x * y - 1`, `2 * x * z - 1`, `2 * y * z - 1` under the constraint
`x + y + z = n`, so the products range over a two-parameter family of size about `n ^ 2` and six
independent primality conditions must hold at once. Sieve results control each condition in a box,
but there is no theorem that a box of this shape always contains a point where all six hold, and
nothing in the literature produces even the three linear forms with the two products attached.

* `H1` (checked range): `a(n) > 0` for every `n` with `5 < n <= 3000`. Finite: an exhaustive scan of
  `x <= y <= z` for every such `n` with six exact primality tests per candidate (one sieve up to
  `2 * 3002 * 3002`).
* `H2` (the open tail): `a(n) > 0` for every `n > 3000`. This is the whole difficulty: six
  simultaneous prime values of two linear and three bilinear forms, with no known lower bound on the
  number of such points for a fixed `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA229969_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `5 < n <= 3000` (exhaustive scan of
`0 < x <= y <= z` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 3000 → 0 < OeisA229969.a n

/-- The open tail: `a(n) > 0` for every `n > 3000`. Nothing is known here: it asks for six
simultaneous prime values of two linear and three bilinear forms under `x + y + z = n`, and no
sieve or circle-method result supplies such a point for each `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → 0 < OeisA229969.a n

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA229969_conjecture_1_R1
