import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# A218469: Number of partitions of n into at most three distinct primes (including 1).

Source: https://oeis.org/A218469
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a218469

-- A `Finset` represents the distinct terms of the partition.  The explicit
-- positivity condition is redundant for a positive target but records that a
-- partition is nonempty.
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ S : Finset ℕ,
        0 < S.card ∧ S.card ≤ 3 ∧
          (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  sorry

end OMA.S_oeis_a218469

