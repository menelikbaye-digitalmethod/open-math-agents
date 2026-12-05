import Mathlib

/-!
# A238134: Number of primes p < n with q = floor((n-p)/4) and prime(q) - q + 1 both prime.

Source: https://oeis.org/A238134
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A238134 (Zhi-Wei Sun, Mar 03 2014): Conjecture: Let m >
0 and n > 2*m + 1 be integers. If m = 1 and 2 | n, or m = 3 and n is not congruent to 1 modulo 6,
or m = 2, 4, 5, ..., then there is a prime p < n such that q = floor((n-p)/m) and prime(q) - q + 1
are both prime.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* floor((n-p)/m) is the natural-number division `(n - p) / m` (p < n). The hypothesis on (m, n) is
  the disjunction of the three cases of the conjecture; `m = 2, 4, 5, ...` is `m = 2 ∨ 4 ≤ m`. The
  terms of the sequence count the primes p for m = 4.
-/

namespace OMA.S_oeis_a238134

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A238134. -/
theorem main : ∀ m n : ℕ, 0 < m → 2 * m + 1 < n → ((m = 1 ∧ 2 ∣ n) ∨ (m = 3 ∧ n % 6 ≠ 1) ∨ m = 2 ∨ 4 ≤ m) →
    ∃ p q : ℕ, p.Prime ∧ p < n ∧ q = (n - p) / m ∧ q.Prime ∧ (pr q - q + 1).Prime := by
  sorry

end OMA.S_oeis_a238134
