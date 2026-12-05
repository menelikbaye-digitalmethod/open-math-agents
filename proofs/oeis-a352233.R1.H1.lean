import OMAReductions.R_oeis_a352233_R1

/-! This proves the membership step of @Ciphore’s reduction by listing
and checking the smaller prime in each unordered representation of 632. -/

theorem OMA.solution : OMA.R_oeis_a352233_R1.H1 := by
  change (OMA.S_oeis_a352233.goldbachReps 632).card = 10
  have pairs : OMA.S_oeis_a352233.goldbachReps 632 =
      {13, 19, 31, 61, 109, 193, 199, 211, 223, 283} := by decide +kernel
  rw [pairs]
  decide
