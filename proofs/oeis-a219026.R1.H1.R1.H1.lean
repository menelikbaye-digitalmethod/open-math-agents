import OMAReductions.R_oeis_a219026_R1_H1_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a219026_R1_H1_R1.H1 := by
  intro n _ h _
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 17, 23, 29, 31, 41, 43, 61, 67, 71, 79, 83, 97, 151, 181, 211, 223, 281, 311, 347, 379, 421, 457], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num at h <;> norm_num
