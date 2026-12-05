import Mathlib

/-!
# A252487: Smallest k such that n^7 = a_1^7 + ... + a_k^7 with 0 < a_i < n

Source: https://oeis.org/A252487
Credit: @Rickxscz

Conjecture (OEIS A252487, offset 2): The sequence a(n), defined for n >= 2 as the
smallest k such that n^7 can be written as a sum of k seventh powers of positive
integers strictly less than n, is bounded by its initial term a(2) = 128.

Conventions:
* For every n >= 2, the set of valid lengths k is nonempty (taking k = n^7 and every
  a_i = 1), so `sInf` returns the exact minimum k.
-/

namespace OMA.S_oeis_a252487

/-- A252487: for `n ≥ 2`, the smallest `k` such that `n ^ 7` is a sum of `k` seventh powers
of positive integers strictly less than `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i) ^ 7 = n ^ 7}

/-- OEIS A252487 conjecture: `a(n)` is bounded by its initial term `a(2)` for all `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n ≤ a 2 := by
  sorry

end OMA.S_oeis_a252487
