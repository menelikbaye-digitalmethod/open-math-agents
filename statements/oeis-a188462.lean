import Mathlib

/-!
# OEIS A188462: least number of 5th powers needed to represent n

Source: https://oeis.org/A188462
Credit: Sudharsan Rajendiran

A188462(n) (offset 1) is the least number of 5th powers of positive integers whose sum is `n`.
Vaughan and Wooley (1995) proved that `a(n) ≤ 17` for all sufficiently large `n`; the OEIS entry
records the conjecture that in fact `a(n) ≤ 6` for all sufficiently large `n`.

Conventions: `a n` is the infimum of the set of `k` such that `n` is a sum of `k` fifth powers of
natural numbers, written as `∃ v : Fin k → ℕ, ∑ i, v i ^ 5 = n`. Allowing zero summands does not
change the least count (zero summands can be dropped), and every `n` is a sum of `n` copies of
`1 ^ 5`, so the set is nonempty. The conjecture is stated as: there is `N` such that
`a n ≤ 6` for all `n ≥ N`.
-/

namespace OMA.S_oeis_a188462

/-- A188462(n): the least number of 5th powers needed to represent `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ v : Fin k → ℕ, ∑ i, v i ^ 5 = n}

theorem main : ∃ N : ℕ, ∀ n ≥ N, a n ≤ 6 := by
  sorry

end OMA.S_oeis_a188462
