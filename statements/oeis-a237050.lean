import Mathlib

/-!
# A237050: Number of ways to write n = i_1 + i_2 + i_3 + i_4 + i_5 (0 < i_1 <= i_2 <= i_3 <= i_4 <= i_5) with i_1, i_2, ..., i_5 not all equal such that the product i_1*i_2*i_3*i_4*i_5 is a fifth power.

Source: https://oeis.org/A237050
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237050 (Zhi-Wei Sun, Feb 02 2014), first sentence:
Conjecture: For each k = 3, 4, ... there is a positive integer M(k) such that any integer n > M(k)
can be written as i_1 + i_2 + ... + i_k with i_1, i_2, ..., i_k positive and not all equal such
that the product i_1*i_2*...*i_k is a k-th power.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, ...).
* The integers i_1, ..., i_k are the values of a function x on `Fin k`; a k-th power is t^k for a
  natural number t.
* `Not all equal` says that two of the values differ. Only the first sentence is formalized (the
  particular values of M(k) are a separate claim). The terms of the sequence count the
  representations for k = 5 up to order.
-/

namespace OMA.S_oeis_a237050

/-- The conjecture recorded in A237050. -/
theorem main : ∀ k : ℕ, 3 ≤ k → ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M < n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    ∑ i, x i = n ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, x i = t ^ k := by
  sorry

end OMA.S_oeis_a237050
