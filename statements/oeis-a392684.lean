import Mathlib

/-!
# A392684: Number of ways to write n as x + y + z with x >= y >= z >= 1 such that lcm(x,y,z) is a product of three consecutive integers.

Source: https://oeis.org/A392684
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A392684 (Zhi-Wei Sun, Jan 19 2026), part (i): (i) For
any integer k > 2, each integer n >= 2^k - 2 can be written as x_1 + ... + x_k with x_1,...,x_k
positive integers such that lcm(x_1,...,x_k) is a product of k consecutive integers.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 3, ...).
* x_1, ..., x_k is a function x on `Fin k` with positive values; the lcm is `Finset.univ.lcm x`.
  Since the lcm is positive, a product of k consecutive integers equal to it can be taken to be
  t*(t+1)*...*(t+k-1) with t a positive integer (a positive product of k consecutive negative
  integers equals the product of their absolute values).
* The terms of the sequence count the representations for k = 3 up to order.
-/

namespace OMA.S_oeis_a392684

/-- The conjecture recorded in A392684. -/
theorem main : ∀ k : ℕ, 2 < k → ∀ n : ℕ, 2 ^ k - 2 ≤ n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t + j) := by
  sorry

end OMA.S_oeis_a392684
