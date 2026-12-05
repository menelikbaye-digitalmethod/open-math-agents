import Mathlib

/-!
# A237049: Number of ordered ways to write n = i + j + k (0 < i <= j <= k) with i,j,k not all equal such that sigma(i)*sigma(j)*sigma(k) is a cube, where sigma(m) denotes the sum of all positive divisors of m.

Source: https://oeis.org/A237049
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237049 (Zhi-Wei Sun, Feb 02 2014), first sentence:
Conjecture: For every k = 2, 3, ... there is a positive integer N(k) such that any integer n >
N(k) can be written as n_1 + n_2 + ... + n_k with n_1, n_2, ..., n_k positive and distinct such
that the product sigma(n_1)*sigma(n_2)*...*sigma(n_k) is a k-th power.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, ...).
* The integers n_1, ..., n_k are the values of a function x on `Fin k`; a k-th power is t^k for a
  natural number t; sigma(m) is the sum of the divisors of m.
* `Distinct` says that x is injective. Only the first sentence is formalized (the particular
  values of N(k) are a separate claim).
-/

namespace OMA.S_oeis_a237049

/-- The conjecture recorded in A237049. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n → ∃ x : Fin k → ℕ, Function.Injective x ∧
    (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ ∃ t : ℕ, ∏ i, (∑ d ∈ (x i).divisors, d) = t ^ k := by
  sorry

end OMA.S_oeis_a237049
