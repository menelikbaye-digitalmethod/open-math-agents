import Mathlib

/-!
# A255679: Least number k such that pi(k*n)^2 = pi(i*n)^2 + pi(j*n)^2 for some 0 < i < j < k.

Source: https://oeis.org/A255679
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A255679 (Zhi-Wei Sun, Jul 11 2015): Conjecture: a(n)
exists for any n > 0. In other words, for each n = 1,2,3,... the sequence pi(k*n) (k = 1,2,3,...)
contains a Pythagorean triple.

Conventions:
* The sequence has offset 1 (data 4, 6, 4, 12, 6, 17, 17, 6, 11, 6, 13, 14, ...).
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* a(n) exists when there are 0 < i < j < k with pi(k*n)^2 = pi(i*n)^2 + pi(j*n)^2, as in the OEIS
  name.
-/

namespace OMA.S_oeis_a255679

/-- The conjecture recorded in A255679. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧
    Nat.primeCounting (k * n) ^ 2 = Nat.primeCounting (i * n) ^ 2 + Nat.primeCounting (j * n) ^ 2 := by
  sorry

end OMA.S_oeis_a255679
