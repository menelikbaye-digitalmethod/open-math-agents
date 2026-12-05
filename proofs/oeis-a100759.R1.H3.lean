import OMAReductions.R_oeis_a100759_R1
import Mathlib

-- Step oeis-a100759.R1.H3
-- Credit: @faddat

theorem OMA.solution : OMA.R_oeis_a100759_R1.H3 := by
  unfold OMA.R_oeis_a100759_R1.H3
  intro k m hkm
  induction m, hkm using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [OMA.S_oeis_a100759.seqList]
    exact ih.trans (List.prefix_append _ _)
