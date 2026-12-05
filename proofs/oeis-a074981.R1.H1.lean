import OMAReductions.R_oeis_a074981_R1

-- Step oeis-a074981.R1.H1: hypothesis H1 of reduction oeis-a074981.R1

/-! Explicit witnesses: odd n = 2k+1 = (k+1)^2 - k^2; n = 4m (m >= 2) = (m+1)^2 - (m-1)^2; 0 = 1^2 - 1^2, 1 = 3^2 - 2^3, 4 = 2^3 - 2^2. -/

theorem OMA.solution : OMA.R_oeis_a074981_R1.H1 := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h
    · subst h; subst hk
      exact ⟨1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · subst h; subst hk
      exact ⟨2, 2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      refine ⟨t + 3, t + 1, 2, 2, by omega, by omega, by norm_num, by norm_num, ?_⟩
      subst hk; ring
  · rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
    · subst h; subst hk
      exact ⟨3, 2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨k + 1, k, 2, 2, by omega, by omega, by norm_num, by norm_num, ?_⟩
      subst hk; ring
