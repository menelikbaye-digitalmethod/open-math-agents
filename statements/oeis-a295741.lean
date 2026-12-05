import Mathlib

/-!
# A295741: a(n) is smallest divisor d of the n-th primorial such that d + prime(n)#/d is prime.

Source: https://oeis.org/A295741
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A295741 (Thomas Ordowski and Robert G. Wilson v, Nov 26
2017), first conjecture: Conjecture: a(n) < prime(n)^2 for n > 0.

Conventions:
* The sequence has offset 0 (data 1, 1, 1, 1, 1, 1, 2, 5, 6, 10, 2, 1, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The n-th primorial prime(n)# (the product of the first n primes) is `primorial (pr n)` for n >=
  1 (Mathlib `primorial m` is the product of the primes <= m). a(n) is the least divisor d of
  prime(n)# with d + prime(n)#/d prime; a(n) < prime(n)^2 says that some such divisor is below
  prime(n)^2. The division is exact.
-/

namespace OMA.S_oeis_a295741

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A295741. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, d ∣ primorial (pr n) ∧
    (d + primorial (pr n) / d).Prime ∧ d < pr n ^ 2 := by
  sorry

end OMA.S_oeis_a295741
