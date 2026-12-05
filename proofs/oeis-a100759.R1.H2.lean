import OMAReductions.R_oeis_a100759_R1
import Mathlib

-- Step oeis-a100759.R1.H2
-- Credit: @faddat

theorem OMA.solution : OMA.R_oeis_a100759_R1.H2 := by
  unfold OMA.R_oeis_a100759_R1.H2
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [OMA.S_oeis_a100759.seqList, ih]
