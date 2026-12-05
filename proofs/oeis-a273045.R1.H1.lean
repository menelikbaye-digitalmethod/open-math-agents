import OMAReductions.R_oeis_a273045_R1
import Mathlib

-- Step oeis-a273045.R1.H1: hypothesis H1 of reduction oeis-a273045.R1
-- Credit: @muhuuh
-- 377 = fib 14, and its decimal digits 3, 7, 7 are nondecreasing.

theorem OMA.solution : OMA.R_oeis_a273045_R1.H1 := by
  refine ⟨⟨14, by decide⟩, ?_⟩
  norm_num
