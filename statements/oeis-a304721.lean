import Mathlib

/-!
# OEIS A304721: numbers m with A304720(m) = 1

Source: https://oeis.org/A304721
Credit: @max-otc

Conjecture: the sequence has only 112 terms (those listed in the b-file).
A304720(n) is the number of k ≥ 0 with n - (4^k - k) positive and squarefree.
Conventions: offset 1, m ranges over positive integers. Since 4^k ≥ k, the natural subtraction 4^k - k is exact. Any k with 4^k - k < m satisfies k < m, so counting k over range m is exact.
Stated as: the set of terms is finite with cardinality 112.
-/

namespace OMA.S_oeis_a304721

/-- A304720(n): number of k ≥ 0 with n - (4^k - k) positive and squarefree. -/
def A (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => 4 ^ k - k < n ∧ Squarefree (n - (4 ^ k - k)))).card

/-- Membership in A304721: m ≥ 1 and A304720(m) = 1. -/
def P (m : ℕ) : Prop := 0 < m ∧ A m = 1

instance : DecidablePred P := fun m => by unfold P; infer_instance

theorem main : {m : ℕ | P m}.Finite ∧ {m : ℕ | P m}.ncard = 112 := by
  sorry

end OMA.S_oeis_a304721
