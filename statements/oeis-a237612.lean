import Mathlib

/-!
# A237612: Least positive integer k such that A000720(k*n) is a square, or 0 if such a number k does not exist.

Source: https://oeis.org/A237612
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237612 (Zhi-Wei Sun, Feb 10 2014): According to the
conjecture in A237598, we should always have 0 < a(n) < prime(n).

Conventions:
* The sequence has offset 1 (data 1, 1, 3, 2, 2, 4, 1, 1, 1, 1, 5, 2, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* A000720(x) = pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* 0 < a(n) < prime(n) says that a positive integer k < prime(n) with pi(k*n) a square (`IsSquare`)
  exists. The statement is for all n >= 1.
-/

namespace OMA.S_oeis_a237612

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A237612. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n)) := by
  sorry

end OMA.S_oeis_a237612
