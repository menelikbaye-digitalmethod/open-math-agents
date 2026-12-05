import OMAReductions.R_oeis_a303702_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a303702_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ k ∈ [0, 2, 3, 4, 5], ∃ m ∈ [0, 1, 3, 5], _).elim fun k h => h.2.elim fun m h => ⟨2 * n - 2 ^ k - 3 ^ m, k, m, h.2⟩
  interval_cases n <;> norm_num
