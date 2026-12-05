import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1.H1 := by
  intro i _
  refine (?_ : ∃ r ∈ [3, 5, 7, 11, 13, 17, 19, 31, 37, 41, 43, 53, 61, 67, 149, 677, 947, 997], _).imp fun _ => (·.2)
  interval_cases i <;> norm_num
