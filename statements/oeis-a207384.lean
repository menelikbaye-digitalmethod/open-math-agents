import Mathlib

namespace OMA.S_oeis_a207384

open Finset

def integerTerm (n : ℕ) : ℕ := n + n.primeCounting

noncomputable def realTerm (n : ℕ) : ℝ :=
  n + (n + 1 : ℝ) / Real.log (n + 1)

/-- The difference of successive integer-term ranks is one plus the
number of intervening real terms. For ties, put the integer term first.
Every real term at index k >= 1 is greater than k, so the count is finite. -/
noncomputable def gap (n : ℕ) : ℕ := by
  classical
  exact 1 + ((Icc 1 (integerTerm (n + 1))).filter
    (fun k => (integerTerm n : ℝ) ≤ realTerm k ∧ realTerm k < integerTerm (n + 1))).card

/-- The A207384 rank differences all belong to {1,2,3}. -/
theorem main : ∀ n : ℕ, 0 < n → gap n ∈ ({1, 2, 3} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a207384
