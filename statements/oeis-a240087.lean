import Mathlib

/-!
# A240087: Smallest difference to start a prime arithmetic progression of three or more terms with the n-th prime number.

Source: https://oeis.org/A240087
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A240087 (Lei Zhou, Mar 31 2014): It is conjectured that
this sequence is defined for all odd prime numbers.

Conventions:
* The sequence has offset 2 (data 2, 6, 6, 18, 24, 36, 24, 24, 30, 6, 36, 6, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A prime arithmetic progression of three or more terms started by prime(n) with difference d > 0
  consists of primes prime(n), prime(n) + d, prime(n) + 2d, ... in which prime(n) is the first
  term, i.e. prime(n) - d is not a prime (this reading of `start` is the one matching the data:
  a(5) = 18, since 5, 11, 17, 23 makes 11 a non-starting term for d = 6). In ℕ, prime(n) - d is
  truncated to 0 (not prime) when d >= prime(n). The sequence is defined at the odd prime prime(n)
  (n >= 2, the offset) when such a d exists (a longer progression contains a three-term one with
  the same start).
-/

namespace OMA.S_oeis_a240087

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A240087. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ d : ℕ, 0 < d ∧ (pr n + d).Prime ∧ (pr n + 2 * d).Prime ∧
    ¬ (pr n - d).Prime := by
  sorry

end OMA.S_oeis_a240087
