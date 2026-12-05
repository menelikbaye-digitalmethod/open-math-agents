import OMAReductions.R_oeis_a240233_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a240233_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [5, 7, 11, 13, 17, 23, 29, 37, 41, 53, 61, 67, 71, 73, 79, 83, 97, 109, 173, 211, 229, 281, 307, 509, 563, 577, 641, 659], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
