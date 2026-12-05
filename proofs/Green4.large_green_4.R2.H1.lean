import OMAReductions.R_Green4_large_green_4_R2

-- Step Green4.large_green_4.R2.H1: hypothesis H1 of reduction Green4.large_green_4.R2
-- Credit: @Stackcalw
-- Reduction by @max-otc (PR 51958).

theorem OMA.solution : OMA.R_Green4_large_green_4_R2.H1 := by
  intro n x I a ha b hb hab
  exact Set.disjoint_left.mp ha.2 (Set.mem_image_of_mem _ hb.1) hab.1
