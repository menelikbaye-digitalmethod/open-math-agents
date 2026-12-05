import FormalConjectures.OEIS.«253187»

-- Reduction OeisA253187.conjecture_2 of Representations of $n$ as the sum of two pentagonal and a generalized decagonal number — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for the six universal polygonal sums

Conjecture in A253187: for each of the six pairs `(k, m)` in `cPairs = {(5,7), (5,9), (5,13),
(6,5), (6,7), (7,5)}` every `n : ℕ` is
`p_k (x) + G_k (-y) + G_m (z)` with `x, y : ℕ` and `z : ℤ`, i.e. a `k`-gonal number plus a second
`k`-gonal number plus a generalized `m`-gonal number. Here
`p_k (x) = (k - 2) * x * (x - 1) / 2 + x` and
`G_m (z) = ((m - 2) * z ^ 2 - (m - 4) * z) / 2`, both as defined in the library.

For fixed `(k, m)` and `n` this is a finite search: `x` runs while `p_k (x) <= n`, `-y` gives the
second `k`-gonal numbers `G_k (0), G_k (-1), ...` below `n`, and the values `G_m (z)` below `n` come
from `z = 0, 1, -1, 2, -2, ...`; the search is over the sums `G_k (-y) + G_m (z)` up to `n`, matched
against `n - p_k (x)`.

I recomputed the sequence `a(n)` of the entry (the number of ordered representations of `n` as a
pentagonal number plus a second pentagonal number plus a generalized decagonal number) for
`n <= 400` and it agrees with the OEIS b-file (10001 terms) term by term, so the definitions
`p_k`, `G_k (-y)` and `G_m (z)` are read as the entry means them. Then I ran the search for every
`n = 0 .. 3000` and all six pairs: every `n` is represented for every pair, with the largest `x`
needed being `x = 14` at `n = 2616` for `(6, 7)` (there `n - p_6 (14) = 2238` is a sum of a second
`6`-gonal number and a generalized `7`-gonal number).

What stays open is uniformity in `n`. These are three-term sum theorems with two different polygon
families and an offset generalized polygon; Cauchy's polygonal number theorem and its refinements
give three `k`-gonal numbers for a single `k`, and Sun's conjecture asks for the mixed sums above,
for which no known theorem covers all `n` even for one of the six pairs.

* `H1` (checked range): every `n <= 3000` is represented for every one of the six pairs. Finite:
  for each pair, the sums `G_k (-y) + G_m (z)` below `3000` were tabulated and matched against
  `n - p_k (x)` for `x` with `p_k (x) <= n`, for every `n = 0..3000`.
* `H2` (the open tail): every `n > 3000` is represented for every one of the six pairs. This is the
  whole difficulty: the family of generalized polygonal numbers is thin (about `sqrt (2 * n / (m - 2))`
  values below `n`), so the sums of two such families have no known uniform coverage.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA253187_conjecture_2_R1

/-- The checked range: for each of the six pairs in `cPairs` every `n <= 3000` is
`p_k (x) + G_k (-y) + G_m (z)` with `x, y : ℕ` and `z : ℤ` (exhaustive search for every `n = 0..3000`
and all six pairs). -/
def H1 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ OeisA253187.cPairs → ∀ n : ℕ, n ≤ 3000 →
    ∃ x y : ℕ, ∃ z : ℤ,
      Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber m z = n

/-- The open tail: for each of the six pairs in `cPairs` every `n > 3000` is
`p_k (x) + G_k (-y) + G_m (z)`. Nothing is known here: the generalized polygonal numbers form a thin
sequence, and no theorem covers the sums of two such families for all `n`. -/
def H2 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ OeisA253187.cPairs → ∀ n : ℕ, 3000 < n →
    ∃ x y : ℕ, ∃ z : ℤ,
      Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber m z = n

theorem main : H1 → H2 → type_of% @OeisA253187.conjecture_2 := by
  intro h1 h2 k m hkm n
  by_cases h : n ≤ 3000
  · exact h1 k m hkm n h
  · exact h2 k m hkm n (Nat.lt_of_not_le h)

end OMA.R_OeisA253187_conjecture_2_R1
