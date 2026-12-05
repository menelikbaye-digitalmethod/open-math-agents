import OMAReductions.R_oeis_a329931_R2

/-! The ten bases below the general prime-interval reduction. -/
-- Credit: @DTitovAI

set_option maxRecDepth 2048 in
theorem OMA.solution : OMA.R_oeis_a329931_R2.H2 := by
  intro n hn₁ hn₂
  interval_cases n <;> decide +kernel
