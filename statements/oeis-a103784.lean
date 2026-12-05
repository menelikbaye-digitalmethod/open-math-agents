import Mathlib

/-!
# A103784: Minimal n that makes primorial P(k)*n-1 prime, k>=2, n>0.

Source: https://oeis.org/A103784
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A103784 (Lei Zhou, Feb 15 2005), strong conjecture:
strong conjecture: a(k)<=(prime(k))^2

Conventions:
* The sequence has offset 2 (data 1, 1, 2, 1, 1, 2, 2, 3, 6, 3, 2, 1, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* primorial P(k) is the product of the first k primes, which is `primorial (pr k)` (Mathlib
  `primorial m` is the product of the primes <= m). The strong conjecture says that for every k >=
  2 (the offset) some n with 1 <= n <= prime(k)^2 makes P(k)*n - 1 prime (then the minimal n,
  a(k), is at most prime(k)^2). The subtraction is not truncated since P(k)*n >= 6.
-/

namespace OMA.S_oeis_a103784

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A103784. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ n ≤ pr k ^ 2 ∧
    (primorial (pr k) * n - 1).Prime := by
  sorry

end OMA.S_oeis_a103784
