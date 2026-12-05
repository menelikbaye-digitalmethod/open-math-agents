import Mathlib

/-!
# OEIS A092959: least square of the form (product of n successive terms of an arithmetic progression) + 1

Source: https://oeis.org/A092959
Credit: @max-otc

Claim (conjecture on the OEIS page): no term of the sequence is zero. Equivalently, for every n ≥ 1
there are positive integers a, d such that a(a+d)(a+2d)...(a+(n-1)d) + 1 is a perfect square.
Conventions: offset 1; all terms of the progression are positive, so a ≥ 1 and the common
difference d ≥ 1. This d ≥ 1 is inferred from the listed values (d = 0 would give 9 for n = 3, not 16).
The sequence is the least such square, or 0 if none exists (sInf of the empty set in ℕ is 0).
-/

namespace OMA.S_oeis_a092959

/-- The set of squares equal to a product of n successive terms of a positive arithmetic
progression, plus 1. -/
def S (n : ℕ) : Set ℕ :=
  {m | IsSquare m ∧ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ m = (∏ i ∈ Finset.range n, (a + i * d)) + 1}

/-- A092959: the least element of `S n`, or 0 if the set is empty. -/
noncomputable def a (n : ℕ) : ℕ := sInf (S n)

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a092959
