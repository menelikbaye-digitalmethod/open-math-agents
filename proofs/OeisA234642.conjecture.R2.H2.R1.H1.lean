import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H2_R1.H1 := by
  intro t _ h _
  refine (?_ : ∃ p ∈ [5, 7, 13, 17, 19, 29, 31, 37, 53, 83, 251, 631], _).imp fun _ => (·.2)
  interval_cases t <;> norm_num at h <;> norm_num
