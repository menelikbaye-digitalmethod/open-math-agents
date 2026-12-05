import Mathlib

/-!
# A339869: Carmichael numbers k for which A053575(k) [the odd part of phi] divides k-1.

Source: https://oeis.org/A339869
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A339869 (Antti Karttunen, Dec 22 2020), Lehmer
conjecture quoted in the first comment: Lehmer conjectured that the equation k * phi(n) = n - 1
(with k integer) has no solutions for any composite n (i.e., when k > 1).

Conventions:
* The sequence has offset 1 (data 561, 1105, 2465, 6601, 8911, 10585, 46657, 62745, 162401,
  410041, 449065, 5148001, ...).
* phi is `Nat.totient`; composite means n > 1 and not prime. The equation k * phi(n) = n - 1 is
  stated in ℕ (n - 1 is not truncated for n > 1); a nonnegative k suffices since both sides are
  nonnegative.
-/

namespace OMA.S_oeis_a339869

/-- The conjecture recorded in A339869. -/
theorem main : ∀ n k : ℕ, 1 < n → ¬ n.Prime → k * Nat.totient n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a339869
