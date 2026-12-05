import OMAReductions.R_oeis_a266230_R1

theorem OMA.solution : OMA.R_oeis_a266230_R1.H1 := by
  rintro m (rfl | h | h)
  · exact ⟨3, 1, 2, by norm_num⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = 5 - 42 * t := ⟨(5 - m).toNat / 42, by omega⟩
    refine ⟨t ^ 3 + 3 * t ^ 2 + 9 * t + 11, 2 * t + 1, t ^ 2 + 2 * t + 5, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, m = 54 * s + 81 := ⟨(m - 81).toNat / 54, by omega⟩
    refine ⟨s ^ 3 + 9 * s ^ 2 + 21 * s + 13, 2 * s + 5, s ^ 2 + 6 * s + 5, ?_, ?_, ?_, ?_⟩ <;> first | positivity | ring
