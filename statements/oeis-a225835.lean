import Mathlib

/-!
# A225835: Smallest prime p such that there is a prime q satisfying (2*n + 1)*p^2 - (2*n-1)*q^2 = 2, or 0 if no such p exists.

Source: https://oeis.org/A225835
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A225835 (Irina Gerasimova, May 16 2013), last comment:
Conjecture: a(6) = a(7) = 0.

Conventions:
* The sequence has offset 1 (data 3, 26839, 11, 239, 379, ...).
* a(n) = 0 means that there are no primes p, q with (2n+1)p^2 - (2n-1)q^2 = 2; for n = 6 and n = 7
  the equations are 13p^2 - 11q^2 = 2 and 15p^2 - 13q^2 = 2, stated in ℕ in the equivalent form
  13p^2 = 11q^2 + 2 (respectively 15p^2 = 13q^2 + 2).
-/

namespace OMA.S_oeis_a225835

/-- The conjecture recorded in A225835. -/
theorem main : (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 * p ^ 2 = 11 * q ^ 2 + 2) ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 15 * p ^ 2 = 13 * q ^ 2 + 2 := by
  sorry

end OMA.S_oeis_a225835
