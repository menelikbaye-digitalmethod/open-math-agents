import Mathlib

/-!
# A233386: Number of ways to write n = i + j + k with 0 < i <= j <= k and i, j, k not all equal such that phi(i)*phi(j)*phi(k) is a cube.

Source: https://oeis.org/A233386
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A233386 (Zhi-Wei Sun, Feb 02 2014): Conjecture: For
each k = 3, 4, ..., any integer n >= 3*k can be written as n_1 + n_2 + ... + n_k with n_1, n_2,
..., n_k positive and not all equal such that the product phi(n_1)*phi(n_2)*...*phi(n_k) is a k-th
power.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 2, 3, ...).
* The integers n_1, ..., n_k are the values of a function x on `Fin k`; a k-th power is t^k for a
  natural number t; phi is `Nat.totient`.
* `Not all equal` says that two of the values differ. The terms of the sequence count the
  representations for k = 3 up to order.
-/

namespace OMA.S_oeis_a233386

/-- The conjecture recorded in A233386. -/
theorem main : ∀ k n : ℕ, 3 ≤ k → 3 * k ≤ n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, Nat.totient (x i) = t ^ k := by
  sorry

end OMA.S_oeis_a233386
