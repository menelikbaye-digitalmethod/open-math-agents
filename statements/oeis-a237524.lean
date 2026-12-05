import Mathlib

/-!
# A237524: Number of ordered ways to write n = i + j + k with 0 < i <= j <= k such that phi(i*j*k) is a cube, where phi(.) is Euler's totient function.

Source: https://oeis.org/A237524
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237524 (Zhi-Wei Sun, Feb 09 2014): Conjecture: For
each k = 3, 4, ..., any integer n > 2*k + 1 can be written as a sum of k positive integers n_1,
n_2, ..., n_k such that phi(n_1*n_2*...*n_k) is a k-th power.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 1, 0, 0, 0, 1, 4, 3, 2, 2, ...).
* The integers n_1, ..., n_k are the values of a function x on `Fin k`; a k-th power is t^k for a
  natural number t; phi is `Nat.totient`.
* The terms of the sequence count the representations for k = 3 up to order.
-/

namespace OMA.S_oeis_a237524

/-- The conjecture recorded in A237524. -/
theorem main : ∀ k n : ℕ, 3 ≤ k → 2 * k + 1 < n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    ∃ t : ℕ, Nat.totient (∏ i, x i) = t ^ k := by
  sorry

end OMA.S_oeis_a237524
