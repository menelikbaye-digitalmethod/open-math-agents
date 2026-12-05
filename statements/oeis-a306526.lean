import Mathlib

/-!
# OEIS A306526 — density of bases with coincident crossings

Sources: https://oeis.org/A306526 and https://oeis.org/A306521
Credit: @FASCKS
-/

namespace OMA.S_oeis_a306526

open Filter

/-- Count numbers up to the bound whose base expansion has a zero digit, including zero itself. -/
def zeroDigitCount (base bound : ℕ) : ℕ :=
  ((Finset.range (bound + 1)).filter fun k => k = 0 ∨ 0 ∈ Nat.digits base k).card

/-- A306521 and A306526 agree when the same bound is both of their defining extrema. -/
def crossingsCoincide (base : ℕ) : Prop :=
  ∃ bound : ℕ,
    IsLeast {k : ℕ | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount base k} bound ∧
    IsGreatest {k : ℕ | zeroDigitCount base k ≤ Nat.primeCounting k} bound

/-- Count the bases from 2 through the bound for which the two crossings coincide. -/
noncomputable def coincidentBaseCount (bound : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 bound).filter crossingsCoincide).card

theorem main :
    Tendsto (fun n : ℕ => (coincidentBaseCount n : ℝ) / (n : ℝ))
      atTop (nhds (1 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a306526
