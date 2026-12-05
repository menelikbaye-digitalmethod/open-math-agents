import OMAReductions.R_oeis_a219026_R1_H2_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a219026_R1_H2_R1.H1 := by
  intro n _ h _
  refine (?_ : ∃ p ∈ [3, 7, 11, 13, 17, 29, 31, 37, 41, 43, 61, 67, 71, 83, 97, 103, 107, 151, 157, 197, 233, 317, 331, 409, 421], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num at h <;> norm_num
