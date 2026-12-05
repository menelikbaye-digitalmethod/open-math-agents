import Mathlib

/-!
# OEIS A257639: Position of the maximum in row n of the distinct-parts partition triangle

Source: https://oeis.org/A257639
Credit: Sudharsan Rajendiran

A257639(n) is the minimal position at which the maximal value of row `n` appears in row `n` of
triangle A008289, where A008289(n, k) is the number of partitions of `n` into exactly `k` distinct
parts. The entry conjectures that for `n ≥ 22` there is a unique maximal value in row `n` of
A008289, i.e. the maximum of `k -> A008289(n, k)` is attained at exactly one `k`.

Conventions: a partition of `n` into `k` distinct parts is a `k`-element set of positive integers
with sum `n`; such a set is a subset of `{1, ..., n}`, so `Q n k` counts the subsets of
`Finset.Icc 1 n` of cardinality `k` and sum `n`. Uniqueness of the maximum is stated as: some `k`
has `Q n j < Q n k` for all `j ≠ k` (all `j : ℕ`; the values outside the row are `0`).
-/

namespace OMA.S_oeis_a257639

/-- A008289(n, k): the number of partitions of `n` into exactly `k` distinct parts. -/
def Q (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun s => s.card = k ∧ ∑ i ∈ s, i = n).card

theorem main : ∀ n : ℕ, 22 ≤ n → ∃ k : ℕ, ∀ j : ℕ, j ≠ k → Q n j < Q n k := by
  sorry

end OMA.S_oeis_a257639
