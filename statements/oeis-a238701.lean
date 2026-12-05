import Mathlib

/-!
# A238701: Number of primes p < n with q = floor((n-p)/4) and q^2 - 2 both prime.

Source: https://oeis.org/A238701
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A238701 (Zhi-Wei Sun, Mar 03 2014): Conjecture: Let m >
0 and n > 2*m + 1 be integers. If m = 1 and 2 | n, or m = 3 and n is not congruent to 1 modulo 6,
or m = 2, 4, 5, ..., then there is a prime p < n with q = floor((n-p)/m) and q^2 - 2 both prime.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, ...).
* floor((n-p)/m) is the natural-number division `(n - p) / m` (p < n). The hypothesis on (m, n) is
  the disjunction of the three cases of the conjecture; `m = 2, 4, 5, ...` is `m = 2 ∨ 4 ≤ m`. The
  terms of the sequence count the primes p for m = 4.
-/

namespace OMA.S_oeis_a238701

/-- The conjecture recorded in A238701. -/
theorem main : ∀ m n : ℕ, 0 < m → 2 * m + 1 < n → ((m = 1 ∧ 2 ∣ n) ∨ (m = 3 ∧ n % 6 ≠ 1) ∨ m = 2 ∨ 4 ≤ m) →
    ∃ p q : ℕ, p.Prime ∧ p < n ∧ q = (n - p) / m ∧ q.Prime ∧ (q ^ 2 - 2).Prime := by
  sorry

end OMA.S_oeis_a238701
