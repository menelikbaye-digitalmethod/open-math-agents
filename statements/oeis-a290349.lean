import Mathlib

/-!
# OEIS A290349: least multiplier making n times it a congruent number

Source: https://oeis.org/A290349
Credit: Sudharsan Rajendiran

A290349(n) (offset 1) is the least positive integer `k` such that `k * n` is a congruent number
(A003273). The entry remarks that, conditional on the Birch and Swinnerton-Dyer conjecture, the only
values of the sequence are `1, 2, 3, 5`. Since BSD is not available in Mathlib, we state the
assertion itself: for every `n ≥ 1`, `a(n) ∈ {1, 2, 3, 5}`, i.e. one of `n, 2n, 3n, 5n` is
congruent (this is not known unconditionally).

Conventions: a positive integer `m` is congruent if it is the area of a right triangle with
rational sides: `∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ x^2 + y^2 = z^2 ∧ x * y / 2 = m`. The least
multiplier is `sInf {k | 1 ≤ k ∧ IsCongruent (k * n)}` (which would be `0` if no multiplier
existed, so the statement also asserts existence).
-/

namespace OMA.S_oeis_a290349

/-- `m` is a congruent number: a positive integer that is the area of a right triangle with
rational sides. -/
def IsCongruent (m : ℕ) : Prop :=
  0 < m ∧ ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y / 2 = m

/-- A290349(n): the least positive multiplier `k` such that `k * n` is a congruent number. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ IsCongruent (k * n)}

/-- Every value of A290349 is one of `1, 2, 3, 5`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 3, 5} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a290349
