import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ k ∈ [2, 4, 6, 12, 14, 18, 24, 30, 60, 66, 72, 78, 90, 120, 150], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
