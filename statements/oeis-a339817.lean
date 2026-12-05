import Mathlib

/-!
# A339817: Squarefree numbers k > 1 for which the 2-adic valuation of phi(k) does not exceed the 2-adic valuation of k-1.

Source: https://oeis.org/A339817
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A339817 (Antti Karttunen, Dec 19 2020), Lehmer
conjecture quoted in the second comment: Lehmer conjectured that there are no solutions such that
n is composite (and thus y > 1).

Conventions:
* The sequence has offset 1 (data 2, 3, 5, 7, 11, 13, 17, 19, 21, 23, 29, 31, ...).
* phi is `Nat.totient`; composite means n > 1 and not prime. The equation y * phi(n) = n - 1 is
  stated in ℕ (n - 1 is not truncated for n > 1); a nonnegative y suffices since both sides are
  nonnegative.
* The quoted sentence refers to the equation y * phi(n) = n - 1 of the preceding sentence.
-/

namespace OMA.S_oeis_a339817

/-- The conjecture recorded in A339817. -/
theorem main : ∀ n y : ℕ, 1 < n → ¬ n.Prime → y * Nat.totient n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a339817
