import Mathlib

/-!
# A237614: Least positive integer k with A000720(k*n) divisible by n, or 0 if such a number k does not exist.

Source: https://oeis.org/A237614
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237614 (Zhi-Wei Sun, Feb 10 2014): According to the
conjecture in A237597, we should always have 0 < a(n) < prime(n).

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 6, 11, 11, 7, 3, 3, 3, 8, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* A000720(x) = pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* 0 < a(n) < prime(n) says that a positive integer k < prime(n) with pi(k*n) divisible by n
  exists. The statement is for all n >= 1.
-/

namespace OMA.S_oeis_a237614

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A237614. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ n ∣ Nat.primeCounting (k * n) := by
  sorry

end OMA.S_oeis_a237614
