import Mathlib

/-!
# A103783: Primes of the form primorial P(k)*n-1 with minimal n, n>0, k>=2.

Source: https://oeis.org/A103783
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A103783 (Lei Zhou, Feb 15 2005), strong conjecture:
strong conjecture: n<(prime(k))^2

Conventions:
* The sequence has offset 1 (data 5, 29, 419, 2309, 30029, 1021019, 19399379, 669278609,
  38818159379, 601681470389, 14841476269619, 304250263527209, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* primorial P(k) is the product of the first k primes, which is `primorial (pr k)` (Mathlib
  `primorial m` is the product of the primes <= m). The strong conjecture says that for every k >=
  2 some n with 1 <= n < prime(k)^2 makes P(k)*n - 1 prime (then the minimal n is below
  prime(k)^2). The subtraction is not truncated since P(k)*n >= 6.
-/

namespace OMA.S_oeis_a103783

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A103783. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ n < pr k ^ 2 ∧
    (primorial (pr k) * n - 1).Prime := by
  sorry

end OMA.S_oeis_a103783
