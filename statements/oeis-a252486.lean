import Mathlib

/-!
# A252486: Smallest k such that n^6 = a_1^6 + ... + a_k^6 with 0 < a_i < n

Source: https://oeis.org/A252486
Credit: @Rickxscz

Conjecture (OEIS A252486, offset 2): The sequence a(n), defined for n >= 2 as the
smallest k such that n^6 can be written as a sum of k sixth powers of positive
integers strictly less than n, is bounded by its initial term a(2) = 64.

Conventions:
* For every n >= 2, the set of valid lengths k is nonempty (taking k = n^6 and every
  a_i = 1), so `sInf` returns the exact minimum k.
-/

namespace OMA.S_oeis_a252486

/-- A252486: for `n ≥ 2`, the smallest `k` such that `n ^ 6` is a sum of `k` sixth powers
of positive integers strictly less than `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i) ^ 6 = n ^ 6}

/-- OEIS A252486 conjecture: `a(n)` is bounded by its initial term `a(2)` for all `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n ≤ a 2 := by
  sorry

end OMA.S_oeis_a252486
