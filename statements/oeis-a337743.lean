import Mathlib

/-!
# A337743: Number of ways to write n as x^2 + y^2 + z^2 + w^2 with x + 2*y a power of four (including 4^0 = 1), where x, y, z, w are nonnegative integers with z <= w.

Source: https://oeis.org/A337743
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A337743 (Zhi-Wei Sun, Oct 30 2020), Conjecture 1, first
sentence: Conjecture 1: a(n) > 0 if n is neither of the form 4^k*(4*m+3) (k>=0, m>=0) nor of the
form 2^(4*k+3)*101 (k>=0).

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 3, 3, 1, 1, 3, 2, 1, 1, ...).
* a(n) > 0 says that n = x^2 + y^2 + z^2 + w^2 with x, y, z, w natural numbers and x + 2*y a power
  of four 4^a (a >= 0). The statement is for positive integers n (the offset is 1).
* Only the first sentence of Conjecture 1 is formalized.
-/

namespace OMA.S_oeis_a337743

/-- The conjecture recorded in A337743. -/
theorem main : ∀ n : ℕ, 0 < n → (¬ ∃ k m : ℕ, n = 4 ^ k * (4 * m + 3)) → (¬ ∃ k : ℕ, n = 2 ^ (4 * k + 3) * 101) →
    ∃ x y z w a : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y = 4 ^ a := by
  sorry

end OMA.S_oeis_a337743
