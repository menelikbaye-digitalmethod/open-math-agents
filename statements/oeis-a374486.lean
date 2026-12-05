import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a374486

/-- Representations as a sum of `j` positive squares, counted once each by
putting their positive square roots in increasing order with ties allowed. -/
noncomputable def squarePartitionCount (j n : ℕ) : ℕ :=
  {a : Fin j → ℕ | Monotone a ∧ (∀ i, 0 < a i) ∧ (∑ i, (a i) ^ 2) = n}.ncard

/-- The least positive sum with `k` representations exists for every
sufficiently large number of summands. Existence of a sum suffices,
since any nonempty set of positive natural numbers has a least element. -/
def EventuallyExists (k : ℕ) : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∃ n : ℕ, 0 < n ∧ squarePartitionCount j n = k

/-- Conjecture 4.1 of Benfield et al., also recorded in A374486.
Source: https://oeis.org/A374486 and https://d-nb.info/1363060198/34 -/
theorem main :
    Set.Infinite {k : ℕ | 0 < k ∧ EventuallyExists k} ∧
    Set.Infinite {k : ℕ | 0 < k ∧ ¬ EventuallyExists k} := by
  sorry

end OMA.S_oeis_a374486
