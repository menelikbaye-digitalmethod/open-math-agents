import Mathlib

/-!
# A400541: Number of ways to write 2n as the sum of two integers each of which has an odd number of prime factors counted with multiplicity.

Source: https://oeis.org/A400541
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A400541 (Ya-Ping Lu, Sep 29 2026), the assertion a(n)
>= 1 for all n: a(n) >= 1 is the Liouville version of the Goldbach conjecture.

Conventions:
* The sequence has offset 2 (data 1, 1, 1, 3, 1, 3, 3, 2, 4, 4, 4, 4, ...).
* The number of prime factors counted with multiplicity is `ArithmeticFunction.cardFactors`
  (Omega). The two summands are positive integers (1, with Omega(1) = 0 even, is excluded
  automatically). a(n) >= 1 says that 2n = x + y with Omega(x) and Omega(y) odd; the range is n >=
  2 (the offset).
-/

namespace OMA.S_oeis_a400541

/-- The conjecture recorded in A400541. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
    Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
  sorry

end OMA.S_oeis_a400541
