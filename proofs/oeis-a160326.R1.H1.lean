import OMAReductions.R_oeis_a160326_R1

-- Step oeis-a160326.R1.H1: Nat.eq_sq_add_sq_iff read right to left.

theorem OMA.solution : OMA.R_oeis_a160326_R1.H1 :=
  fun n => Nat.eq_sq_add_sq_iff.2
