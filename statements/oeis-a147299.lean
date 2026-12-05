import Mathlib

/-!
# OEIS A147299: Maximum radical of a split of n

Source: https://oeis.org/A147299 (Artur Jasinski, 2008)
Credit: @rantech-za

This is the defining maximum in the OEIS entry, not a claim about the abc
conjecture. We use all `m` with `0 < m < n`, as in the entry's definition and
Ivan Neretin's program. The older program also tests coprimality; the
definition does not. Since `m < n`, natural subtraction gives the positive
summand `n - m`. The first index is 2, where the only split is `1 + 1`.
The terms are radical values, not the maximizing indices of A147301.
-/

namespace OMA.S_oeis_a147299

/-- The product of the distinct prime divisors of `m * n * (n - m)`. -/
def radAt (n m : ℕ) : ℕ :=
  (m * n * (n - m)).primeFactors.prod id

/-- The sequence indexed by `n` itself. Values below 2 are not OEIS terms. -/
def a (n : ℕ) : ℕ :=
  (Finset.Ioo 0 n).sup (radAt n)

/-- For each index, the value is attained and bounds every radical of an eligible split. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    IsGreatest (radAt n '' Set.Ioo 0 n) (a n) := by
  sorry

end OMA.S_oeis_a147299
