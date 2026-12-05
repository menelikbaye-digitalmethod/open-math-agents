import OMAReductions.R_oeis_a352629_R1

-- Step oeis-a352629.R1.H1: hypothesis H1 of reduction oeis-a352629.R1
-- Credit: @josusanmartin
-- Explicit witnesses a b c d for each n up to 200, found by search.

lemma oma_c1 : ∀ n : ℕ, 0 ≤ n → n ≤ 99 → ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 9 * d ^ 4 + 3 * c ^ 2 * d ^ 2 = n := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 1, 0, 0, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num⟩
  · exact ⟨2, 0, 0, 0, by norm_num⟩
  · exact ⟨2, 0, 1, 0, by norm_num⟩
  · exact ⟨2, 1, 0, 0, by norm_num⟩
  · exact ⟨2, 1, 1, 0, by norm_num⟩
  · exact ⟨0, 2, 0, 0, by norm_num⟩
  · exact ⟨3, 0, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, 1, by norm_num⟩
  · exact ⟨3, 1, 0, 0, by norm_num⟩
  · exact ⟨2, 2, 0, 0, by norm_num⟩
  · exact ⟨2, 0, 0, 1, by norm_num⟩
  · exact ⟨1, 0, 1, 1, by norm_num⟩
  · exact ⟨2, 1, 0, 1, by norm_num⟩
  · exact ⟨4, 0, 0, 0, by norm_num⟩
  · exact ⟨3, 2, 0, 0, by norm_num⟩
  · exact ⟨4, 1, 0, 0, by norm_num⟩
  · exact ⟨1, 3, 0, 0, by norm_num⟩
  · exact ⟨3, 1, 0, 1, by norm_num⟩
  · exact ⟨2, 2, 0, 1, by norm_num⟩
  · exact ⟨2, 3, 0, 0, by norm_num⟩
  · exact ⟨2, 3, 1, 0, by norm_num⟩
  · exact ⟨4, 2, 0, 0, by norm_num⟩
  · exact ⟨5, 0, 0, 0, by norm_num⟩
  · exact ⟨3, 2, 0, 1, by norm_num⟩
  · exact ⟨5, 1, 0, 0, by norm_num⟩
  · exact ⟨1, 3, 0, 1, by norm_num⟩
  · exact ⟨4, 0, 1, 1, by norm_num⟩
  · exact ⟨3, 2, 1, 1, by norm_num⟩
  · exact ⟨2, 3, 0, 1, by norm_num⟩
  · exact ⟨0, 4, 0, 0, by norm_num⟩
  · exact ⟨5, 2, 0, 0, by norm_num⟩
  · exact ⟨4, 3, 0, 0, by norm_num⟩
  · exact ⟨4, 3, 1, 0, by norm_num⟩
  · exact ⟨6, 0, 0, 0, by norm_num⟩
  · exact ⟨6, 0, 1, 0, by norm_num⟩
  · exact ⟨6, 1, 0, 0, by norm_num⟩
  · exact ⟨6, 1, 1, 0, by norm_num⟩
  · exact ⟨5, 1, 1, 1, by norm_num⟩
  · exact ⟨3, 4, 0, 0, by norm_num⟩
  · exact ⟨5, 2, 0, 1, by norm_num⟩
  · exact ⟨5, 3, 0, 0, by norm_num⟩
  · exact ⟨6, 2, 0, 0, by norm_num⟩
  · exact ⟨6, 0, 0, 1, by norm_num⟩
  · exact ⟨5, 2, 1, 1, by norm_num⟩
  · exact ⟨6, 1, 0, 1, by norm_num⟩
  · exact ⟨4, 4, 0, 0, by norm_num⟩
  · exact ⟨7, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 5, 0, 0, by norm_num⟩
  · exact ⟨7, 1, 0, 0, by norm_num⟩
  · exact ⟨5, 3, 0, 1, by norm_num⟩
  · exact ⟨6, 2, 0, 1, by norm_num⟩
  · exact ⟨6, 3, 0, 0, by norm_num⟩
  · exact ⟨6, 3, 1, 0, by norm_num⟩
  · exact ⟨5, 3, 1, 1, by norm_num⟩
  · exact ⟨7, 2, 0, 0, by norm_num⟩
  · exact ⟨7, 0, 0, 1, by norm_num⟩
  · exact ⟨3, 5, 0, 0, by norm_num⟩
  · exact ⟨7, 1, 0, 1, by norm_num⟩
  · exact ⟨4, 4, 1, 1, by norm_num⟩
  · exact ⟨7, 0, 1, 1, by norm_num⟩
  · exact ⟨6, 3, 0, 1, by norm_num⟩
  · exact ⟨8, 0, 0, 0, by norm_num⟩
  · exact ⟨8, 0, 1, 0, by norm_num⟩
  · exact ⟨8, 1, 0, 0, by norm_num⟩
  · exact ⟨7, 3, 0, 0, by norm_num⟩
  · exact ⟨6, 4, 0, 0, by norm_num⟩
  · exact ⟨6, 4, 1, 0, by norm_num⟩
  · exact ⟨7, 2, 1, 1, by norm_num⟩
  · exact ⟨4, 3, 2, 1, by norm_num⟩
  · exact ⟨8, 2, 0, 0, by norm_num⟩
  · exact ⟨1, 6, 0, 0, by norm_num⟩
  · exact ⟨1, 6, 1, 0, by norm_num⟩
  · exact ⟨5, 5, 0, 0, by norm_num⟩
  · exact ⟨2, 6, 0, 0, by norm_num⟩
  · exact ⟨6, 4, 0, 1, by norm_num⟩
  · exact ⟨3, 4, 2, 1, by norm_num⟩
  · exact ⟨8, 1, 1, 1, by norm_num⟩
  · exact ⟨7, 3, 1, 1, by norm_num⟩
  · exact ⟨9, 0, 0, 0, by norm_num⟩
  · exact ⟨8, 3, 0, 0, by norm_num⟩
  · exact ⟨9, 1, 0, 0, by norm_num⟩
  · exact ⟨5, 5, 0, 1, by norm_num⟩
  · exact ⟨2, 6, 0, 1, by norm_num⟩
  · exact ⟨6, 5, 0, 0, by norm_num⟩
  · exact ⟨6, 5, 1, 0, by norm_num⟩
  · exact ⟨4, 6, 0, 0, by norm_num⟩
  · exact ⟨9, 2, 0, 0, by norm_num⟩
  · exact ⟨9, 0, 0, 1, by norm_num⟩
  · exact ⟨8, 3, 0, 1, by norm_num⟩
  · exact ⟨9, 1, 0, 1, by norm_num⟩
  · exact ⟨2, 2, 3, 0, by norm_num⟩
  · exact ⟨9, 0, 1, 1, by norm_num⟩
  · exact ⟨6, 5, 0, 1, by norm_num⟩
  · exact ⟨8, 4, 0, 0, by norm_num⟩
  · exact ⟨5, 6, 0, 0, by norm_num⟩
  · exact ⟨0, 7, 0, 0, by norm_num⟩
  · exact ⟨9, 3, 0, 0, by norm_num⟩

lemma oma_c2 : ∀ n : ℕ, 100 ≤ n → n ≤ 199 → ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 9 * d ^ 4 + 3 * c ^ 2 * d ^ 2 = n := by
  intro n h1 h2
  interval_cases n
  · exact ⟨10, 0, 0, 0, by norm_num⟩
  · exact ⟨10, 0, 1, 0, by norm_num⟩
  · exact ⟨10, 1, 0, 0, by norm_num⟩
  · exact ⟨10, 1, 1, 0, by norm_num⟩
  · exact ⟨4, 6, 2, 0, by norm_num⟩
  · exact ⟨8, 4, 0, 1, by norm_num⟩
  · exact ⟨5, 6, 0, 1, by norm_num⟩
  · exact ⟨3, 7, 0, 0, by norm_num⟩
  · exact ⟨10, 2, 0, 0, by norm_num⟩
  · exact ⟨10, 0, 0, 1, by norm_num⟩
  · exact ⟨5, 6, 1, 1, by norm_num⟩
  · exact ⟨10, 1, 0, 1, by norm_num⟩
  · exact ⟨9, 3, 1, 1, by norm_num⟩
  · exact ⟨9, 4, 0, 0, by norm_num⟩
  · exact ⟨8, 5, 0, 0, by norm_num⟩
  · exact ⟨8, 5, 1, 0, by norm_num⟩
  · exact ⟨3, 7, 0, 1, by norm_num⟩
  · exact ⟨10, 2, 0, 1, by norm_num⟩
  · exact ⟨10, 3, 0, 0, by norm_num⟩
  · exact ⟨10, 3, 1, 0, by norm_num⟩
  · exact ⟨3, 7, 1, 1, by norm_num⟩
  · exact ⟨11, 0, 0, 0, by norm_num⟩
  · exact ⟨9, 4, 0, 1, by norm_num⟩
  · exact ⟨11, 1, 0, 0, by norm_num⟩
  · exact ⟨11, 1, 1, 0, by norm_num⟩
  · exact ⟨4, 6, 2, 1, by norm_num⟩
  · exact ⟨9, 4, 1, 1, by norm_num⟩
  · exact ⟨10, 3, 0, 1, by norm_num⟩
  · exact ⟨0, 8, 0, 0, by norm_num⟩
  · exact ⟨11, 2, 0, 0, by norm_num⟩
  · exact ⟨11, 0, 0, 1, by norm_num⟩
  · exact ⟨9, 5, 0, 0, by norm_num⟩
  · exact ⟨10, 4, 0, 0, by norm_num⟩
  · exact ⟨10, 4, 1, 0, by norm_num⟩
  · exact ⟨6, 7, 0, 0, by norm_num⟩
  · exact ⟨6, 7, 1, 0, by norm_num⟩
  · exact ⟨8, 6, 0, 0, by norm_num⟩
  · exact ⟨3, 8, 0, 0, by norm_num⟩
  · exact ⟨11, 2, 0, 1, by norm_num⟩
  · exact ⟨11, 3, 0, 0, by norm_num⟩
  · exact ⟨9, 5, 0, 1, by norm_num⟩
  · exact ⟨10, 4, 0, 1, by norm_num⟩
  · exact ⟨11, 2, 1, 1, by norm_num⟩
  · exact ⟨6, 7, 0, 1, by norm_num⟩
  · exact ⟨12, 0, 0, 0, by norm_num⟩
  · exact ⟨8, 6, 0, 1, by norm_num⟩
  · exact ⟨12, 1, 0, 0, by norm_num⟩
  · exact ⟨7, 7, 0, 0, by norm_num⟩
  · exact ⟨11, 3, 0, 1, by norm_num⟩
  · exact ⟨8, 6, 1, 1, by norm_num⟩
  · exact ⟨10, 5, 0, 0, by norm_num⟩
  · exact ⟨10, 5, 1, 0, by norm_num⟩
  · exact ⟨12, 2, 0, 0, by norm_num⟩
  · exact ⟨11, 4, 0, 0, by norm_num⟩
  · exact ⟨11, 4, 1, 0, by norm_num⟩
  · exact ⟨12, 1, 0, 1, by norm_num⟩
  · exact ⟨7, 7, 0, 1, by norm_num⟩
  · exact ⟨12, 0, 1, 1, by norm_num⟩
  · exact ⟨1, 0, 1, 2, by norm_num⟩
  · exact ⟨10, 5, 0, 1, by norm_num⟩
  · exact ⟨4, 0, 0, 2, by norm_num⟩
  · exact ⟨12, 2, 0, 1, by norm_num⟩
  · exact ⟨12, 3, 0, 0, by norm_num⟩
  · exact ⟨1, 9, 0, 0, by norm_num⟩
  · exact ⟨6, 8, 0, 0, by norm_num⟩
  · exact ⟨6, 8, 1, 0, by norm_num⟩
  · exact ⟨2, 9, 0, 0, by norm_num⟩
  · exact ⟨2, 9, 1, 0, by norm_num⟩
  · exact ⟨4, 2, 0, 2, by norm_num⟩
  · exact ⟨13, 0, 0, 0, by norm_num⟩
  · exact ⟨13, 0, 1, 0, by norm_num⟩
  · exact ⟨13, 1, 0, 0, by norm_num⟩
  · exact ⟨10, 6, 0, 0, by norm_num⟩
  · exact ⟨6, 8, 0, 1, by norm_num⟩
  · exact ⟨3, 2, 1, 2, by norm_num⟩
  · exact ⟨2, 9, 0, 1, by norm_num⟩
  · exact ⟨12, 4, 0, 0, by norm_num⟩
  · exact ⟨13, 2, 0, 0, by norm_num⟩
  · exact ⟨4, 9, 0, 0, by norm_num⟩
  · exact ⟨9, 7, 0, 0, by norm_num⟩
  · exact ⟨13, 1, 0, 1, by norm_num⟩
  · exact ⟨10, 6, 0, 1, by norm_num⟩
  · exact ⟨6, 1, 0, 2, by norm_num⟩
  · exact ⟨12, 1, 2, 1, by norm_num⟩
  · exact ⟨13, 1, 1, 1, by norm_num⟩
  · exact ⟨12, 4, 0, 1, by norm_num⟩
  · exact ⟨13, 2, 0, 1, by norm_num⟩
  · exact ⟨13, 3, 0, 0, by norm_num⟩
  · exact ⟨9, 7, 0, 1, by norm_num⟩
  · exact ⟨12, 4, 1, 1, by norm_num⟩
  · exact ⟨13, 2, 1, 1, by norm_num⟩
  · exact ⟨4, 9, 1, 1, by norm_num⟩
  · exact ⟨8, 8, 0, 0, by norm_num⟩
  · exact ⟨11, 6, 0, 0, by norm_num⟩
  · exact ⟨12, 5, 0, 0, by norm_num⟩
  · exact ⟨7, 1, 0, 2, by norm_num⟩
  · exact ⟨14, 0, 0, 0, by norm_num⟩
  · exact ⟨14, 0, 1, 0, by norm_num⟩
  · exact ⟨14, 1, 0, 0, by norm_num⟩
  · exact ⟨14, 1, 1, 0, by norm_num⟩

lemma oma_c3 : ∀ n : ℕ, 200 ≤ n → n ≤ 200 → ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 9 * d ^ 4 + 3 * c ^ 2 * d ^ 2 = n := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 10, 0, 0, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a352629_R1.H1 := by
  intro n hn
  by_cases oma_c1_h : n ≤ 99
  · exact oma_c1 n (by omega) oma_c1_h
  by_cases oma_c2_h : n ≤ 199
  · exact oma_c2 n (by omega) oma_c2_h
  exact oma_c3 n (by omega) (by omega)
