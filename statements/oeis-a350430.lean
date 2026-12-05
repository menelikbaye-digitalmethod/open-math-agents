import Mathlib

/-!
# OEIS A350430: Smallest n-th power that is a sum of n distinct positive n-th powers in n ways

Source: https://oeis.org/A350430
Credit: Sudharsan Rajendiran

A350430(n) is the smallest `n`-th power which can be represented as the sum of `n` distinct
positive `n`-th powers in exactly `n` ways, or `-1` if none exists (data `1, 625, 157464`; e.g.
`625 = 25^2 = 7^2 + 24^2 = 15^2 + 20^2`). Jon E. Schoenfield conjectures (Dec 2021) that
`a(6) = -1`. We state this: no sixth power `N^6` is the sum of six distinct positive sixth powers in
exactly six ways.

Conventions: a representation of `N^6` is a 6-element set `s` of positive integers with
`∑ x ∈ s, x^6 = N^6` (unordered, as in the examples); every such element is `< N` (for `N ≥ 1`), so
the representations are counted among the 6-element subsets of `Finset.Icc 1 N`, which covers all
of them (for `N = 0` there are none).
-/

namespace OMA.S_oeis_a350430

/-- The number of ways to write `N^6` as a sum of 6 distinct positive sixth powers. -/
def reps (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powersetCard 6 |>.filter fun s => ∑ x ∈ s, x ^ 6 = N ^ 6).card

theorem main : ∀ N : ℕ, reps N ≠ 6 := by
  sorry

end OMA.S_oeis_a350430
