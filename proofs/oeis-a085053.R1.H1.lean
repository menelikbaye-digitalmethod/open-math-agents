import OMAReductions.R_oeis_a085053_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a085053_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ k ∈ [1, 2, 4, 6, 8, 12, 18, 24, 30, 42, 60, 72, 80], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
