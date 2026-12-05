import OMAReductions.R_oeis_a350860_R1

-- Step oeis-a350860.R1.H1: hypothesis H1 of reduction oeis-a350860.R1
-- Credit: @josusanmartin
-- Explicit witnesses w x y z for each n up to 200, found by search.

lemma oma_c1 : ∀ n : ℕ, 0 ≤ n → n ≤ 99 → ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 0, 0, 9, by norm_num⟩
  · exact ⟨0, 0, 9, 9, by norm_num⟩
  · exact ⟨0, 1, 11, 11, by norm_num⟩
  · exact ⟨0, 0, 0, 18, by norm_num⟩
  · exact ⟨0, 0, 9, 18, by norm_num⟩
  · exact ⟨0, 1, 1, 22, by norm_num⟩
  · exact ⟨1, 1, 1, 22, by norm_num⟩
  · exact ⟨0, 0, 18, 18, by norm_num⟩
  · exact ⟨0, 0, 0, 27, by norm_num⟩
  · exact ⟨0, 0, 9, 27, by norm_num⟩
  · exact ⟨0, 1, 7, 29, by norm_num⟩
  · exact ⟨1, 1, 7, 29, by norm_num⟩
  · exact ⟨0, 0, 18, 27, by norm_num⟩
  · exact ⟨0, 3, 18, 27, by norm_num⟩
  · exact ⟨1, 3, 18, 27, by norm_num⟩
  · exact ⟨0, 0, 0, 36, by norm_num⟩
  · exact ⟨0, 0, 9, 36, by norm_num⟩
  · exact ⟨0, 0, 27, 27, by norm_num⟩
  · exact ⟨0, 1, 13, 37, by norm_num⟩
  · exact ⟨0, 0, 18, 36, by norm_num⟩
  · exact ⟨0, 1, 10, 40, by norm_num⟩
  · exact ⟨0, 1, 10, 41, by norm_num⟩
  · exact ⟨1, 1, 10, 41, by norm_num⟩
  · exact ⟨0, 2, 22, 38, by norm_num⟩
  · exact ⟨0, 0, 0, 45, by norm_num⟩
  · exact ⟨0, 0, 9, 45, by norm_num⟩
  · exact ⟨0, 1, 31, 35, by norm_num⟩
  · exact ⟨1, 1, 31, 35, by norm_num⟩
  · exact ⟨0, 0, 18, 45, by norm_num⟩
  · exact ⟨0, 3, 18, 45, by norm_num⟩
  · exact ⟨1, 3, 18, 45, by norm_num⟩
  · exact ⟨0, 0, 36, 36, by norm_num⟩
  · exact ⟨0, 2, 16, 49, by norm_num⟩
  · exact ⟨0, 0, 27, 45, by norm_num⟩
  · exact ⟨0, 1, 5, 53, by norm_num⟩
  · exact ⟨0, 0, 0, 54, by norm_num⟩
  · exact ⟨0, 0, 9, 54, by norm_num⟩
  · exact ⟨0, 1, 26, 49, by norm_num⟩
  · exact ⟨1, 1, 26, 49, by norm_num⟩
  · exact ⟨0, 0, 18, 54, by norm_num⟩
  · exact ⟨0, 0, 36, 45, by norm_num⟩
  · exact ⟨0, 2, 19, 55, by norm_num⟩
  · exact ⟨0, 1, 1, 59, by norm_num⟩
  · exact ⟨1, 1, 1, 59, by norm_num⟩
  · exact ⟨0, 0, 27, 54, by norm_num⟩
  · exact ⟨0, 1, 2, 61, by norm_num⟩
  · exact ⟨1, 1, 2, 61, by norm_num⟩
  · exact ⟨0, 2, 44, 44, by norm_num⟩
  · exact ⟨0, 0, 0, 63, by norm_num⟩
  · exact ⟨0, 0, 9, 63, by norm_num⟩
  · exact ⟨0, 3, 9, 63, by norm_num⟩
  · exact ⟨0, 0, 36, 54, by norm_num⟩
  · exact ⟨0, 0, 18, 63, by norm_num⟩
  · exact ⟨0, 1, 23, 62, by norm_num⟩
  · exact ⟨1, 1, 23, 62, by norm_num⟩
  · exact ⟨0, 2, 26, 62, by norm_num⟩
  · exact ⟨0, 1, 46, 50, by norm_num⟩
  · exact ⟨0, 0, 27, 63, by norm_num⟩
  · exact ⟨0, 1, 17, 67, by norm_num⟩
  · exact ⟨1, 1, 17, 67, by norm_num⟩
  · exact ⟨0, 0, 45, 54, by norm_num⟩
  · exact ⟨0, 1, 11, 70, by norm_num⟩
  · exact ⟨1, 1, 11, 70, by norm_num⟩
  · exact ⟨0, 0, 0, 72, by norm_num⟩
  · exact ⟨0, 0, 9, 72, by norm_num⟩
  · exact ⟨0, 1, 4, 73, by norm_num⟩
  · exact ⟨0, 1, 49, 55, by norm_num⟩
  · exact ⟨0, 0, 18, 72, by norm_num⟩
  · exact ⟨0, 2, 47, 58, by norm_num⟩
  · exact ⟨0, 1, 38, 65, by norm_num⟩
  · exact ⟨1, 1, 38, 65, by norm_num⟩
  · exact ⟨0, 0, 54, 54, by norm_num⟩
  · exact ⟨0, 0, 27, 72, by norm_num⟩
  · exact ⟨0, 0, 45, 63, by norm_num⟩
  · exact ⟨0, 1, 43, 65, by norm_num⟩
  · exact ⟨1, 1, 43, 65, by norm_num⟩
  · exact ⟨0, 2, 50, 61, by norm_num⟩
  · exact ⟨0, 1, 29, 74, by norm_num⟩
  · exact ⟨1, 1, 29, 74, by norm_num⟩
  · exact ⟨0, 0, 36, 72, by norm_num⟩
  · exact ⟨0, 0, 0, 81, by norm_num⟩
  · exact ⟨0, 0, 9, 81, by norm_num⟩
  · exact ⟨0, 1, 41, 71, by norm_num⟩
  · exact ⟨0, 2, 8, 82, by norm_num⟩
  · exact ⟨0, 0, 18, 81, by norm_num⟩
  · exact ⟨0, 3, 18, 81, by norm_num⟩
  · exact ⟨1, 3, 18, 81, by norm_num⟩
  · exact ⟨0, 6, 54, 54, by norm_num⟩
  · exact ⟨0, 0, 45, 72, by norm_num⟩
  · exact ⟨0, 0, 27, 81, by norm_num⟩
  · exact ⟨0, 3, 27, 81, by norm_num⟩
  · exact ⟨1, 3, 27, 81, by norm_num⟩
  · exact ⟨0, 2, 11, 86, by norm_num⟩
  · exact ⟨0, 5, 10, 83, by norm_num⟩
  · exact ⟨1, 5, 10, 83, by norm_num⟩
  · exact ⟨0, 2, 4, 88, by norm_num⟩
  · exact ⟨0, 0, 36, 81, by norm_num⟩
  · exact ⟨0, 0, 63, 63, by norm_num⟩
  · exact ⟨0, 3, 63, 63, by norm_num⟩

lemma oma_c2 : ∀ n : ℕ, 100 ≤ n → n ≤ 199 → ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 0, 0, 90, by norm_num⟩
  · exact ⟨0, 0, 9, 90, by norm_num⟩
  · exact ⟨0, 3, 9, 90, by norm_num⟩
  · exact ⟨1, 3, 9, 90, by norm_num⟩
  · exact ⟨0, 0, 18, 90, by norm_num⟩
  · exact ⟨0, 2, 5, 92, by norm_num⟩
  · exact ⟨0, 0, 45, 81, by norm_num⟩
  · exact ⟨0, 3, 45, 81, by norm_num⟩
  · exact ⟨1, 3, 45, 81, by norm_num⟩
  · exact ⟨0, 0, 27, 90, by norm_num⟩
  · exact ⟨0, 3, 27, 90, by norm_num⟩
  · exact ⟨1, 3, 27, 90, by norm_num⟩
  · exact ⟨2, 2, 4, 88, by norm_num⟩
  · exact ⟨0, 0, 63, 72, by norm_num⟩
  · exact ⟨0, 3, 63, 72, by norm_num⟩
  · exact ⟨0, 1, 17, 95, by norm_num⟩
  · exact ⟨0, 0, 36, 90, by norm_num⟩
  · exact ⟨0, 0, 54, 81, by norm_num⟩
  · exact ⟨0, 3, 54, 81, by norm_num⟩
  · exact ⟨1, 3, 54, 81, by norm_num⟩
  · exact ⟨0, 2, 10, 98, by norm_num⟩
  · exact ⟨0, 0, 0, 99, by norm_num⟩
  · exact ⟨0, 0, 9, 99, by norm_num⟩
  · exact ⟨0, 1, 41, 91, by norm_num⟩
  · exact ⟨1, 1, 41, 91, by norm_num⟩
  · exact ⟨0, 0, 18, 99, by norm_num⟩
  · exact ⟨0, 1, 2, 101, by norm_num⟩
  · exact ⟨1, 1, 2, 101, by norm_num⟩
  · exact ⟨0, 0, 72, 72, by norm_num⟩
  · exact ⟨0, 1, 52, 88, by norm_num⟩
  · exact ⟨0, 0, 27, 99, by norm_num⟩
  · exact ⟨0, 1, 1, 103, by norm_num⟩
  · exact ⟨0, 2, 26, 100, by norm_num⟩
  · exact ⟨0, 1, 44, 94, by norm_num⟩
  · exact ⟨0, 1, 38, 97, by norm_num⟩
  · exact ⟨1, 1, 38, 97, by norm_num⟩
  · exact ⟨0, 0, 54, 90, by norm_num⟩
  · exact ⟨0, 0, 36, 99, by norm_num⟩
  · exact ⟨0, 1, 19, 104, by norm_num⟩
  · exact ⟨0, 1, 43, 97, by norm_num⟩
  · exact ⟨1, 1, 43, 97, by norm_num⟩
  · exact ⟨0, 2, 13, 106, by norm_num⟩
  · exact ⟨0, 5, 26, 101, by norm_num⟩
  · exact ⟨1, 5, 26, 101, by norm_num⟩
  · exact ⟨0, 0, 0, 108, by norm_num⟩
  · exact ⟨0, 0, 9, 108, by norm_num⟩
  · exact ⟨0, 0, 45, 99, by norm_num⟩
  · exact ⟨0, 1, 5, 109, by norm_num⟩
  · exact ⟨0, 0, 18, 108, by norm_num⟩
  · exact ⟨0, 0, 63, 90, by norm_num⟩
  · exact ⟨0, 1, 7, 110, by norm_num⟩
  · exact ⟨1, 1, 7, 110, by norm_num⟩
  · exact ⟨0, 2, 14, 110, by norm_num⟩
  · exact ⟨0, 0, 27, 108, by norm_num⟩
  · exact ⟨0, 1, 32, 107, by norm_num⟩
  · exact ⟨0, 1, 73, 85, by norm_num⟩
  · exact ⟨1, 1, 73, 85, by norm_num⟩
  · exact ⟨0, 0, 54, 99, by norm_num⟩
  · exact ⟨0, 3, 54, 99, by norm_num⟩
  · exact ⟨1, 3, 54, 99, by norm_num⟩
  · exact ⟨0, 0, 36, 108, by norm_num⟩
  · exact ⟨0, 2, 16, 113, by norm_num⟩
  · exact ⟨0, 0, 81, 81, by norm_num⟩
  · exact ⟨0, 3, 81, 81, by norm_num⟩
  · exact ⟨0, 0, 72, 90, by norm_num⟩
  · exact ⟨0, 1, 58, 100, by norm_num⟩
  · exact ⟨0, 1, 26, 113, by norm_num⟩
  · exact ⟨1, 1, 26, 113, by norm_num⟩
  · exact ⟨0, 4, 46, 106, by norm_num⟩
  · exact ⟨0, 0, 0, 117, by norm_num⟩
  · exact ⟨0, 0, 9, 117, by norm_num⟩
  · exact ⟨0, 1, 25, 115, by norm_num⟩
  · exact ⟨1, 1, 25, 115, by norm_num⟩
  · exact ⟨0, 0, 18, 117, by norm_num⟩
  · exact ⟨0, 1, 13, 118, by norm_num⟩
  · exact ⟨1, 1, 13, 118, by norm_num⟩
  · exact ⟨0, 2, 28, 116, by norm_num⟩
  · exact ⟨0, 2, 80, 89, by norm_num⟩
  · exact ⟨0, 0, 27, 117, by norm_num⟩
  · exact ⟨0, 3, 27, 117, by norm_num⟩
  · exact ⟨0, 0, 54, 108, by norm_num⟩
  · exact ⟨0, 0, 81, 90, by norm_num⟩
  · exact ⟨0, 1, 10, 121, by norm_num⟩
  · exact ⟨1, 1, 10, 121, by norm_num⟩
  · exact ⟨0, 2, 2, 122, by norm_num⟩
  · exact ⟨0, 0, 36, 117, by norm_num⟩
  · exact ⟨0, 3, 36, 117, by norm_num⟩
  · exact ⟨0, 1, 85, 89, by norm_num⟩
  · exact ⟨1, 1, 85, 89, by norm_num⟩
  · exact ⟨0, 2, 37, 118, by norm_num⟩
  · exact ⟨0, 5, 29, 118, by norm_num⟩
  · exact ⟨1, 5, 29, 118, by norm_num⟩
  · exact ⟨2, 2, 28, 116, by norm_num⟩
  · exact ⟨0, 0, 63, 108, by norm_num⟩
  · exact ⟨0, 0, 45, 117, by norm_num⟩
  · exact ⟨0, 1, 13, 125, by norm_num⟩
  · exact ⟨0, 0, 0, 126, by norm_num⟩
  · exact ⟨0, 0, 9, 126, by norm_num⟩
  · exact ⟨0, 3, 9, 126, by norm_num⟩
  · exact ⟨1, 3, 9, 126, by norm_num⟩

lemma oma_c3 : ∀ n : ℕ, 200 ≤ n → n ≤ 200 → ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 0, 18, 126, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a350860_R1.H1 := by
  intro n hn
  by_cases oma_c1_h : n ≤ 99
  · exact oma_c1 n (by omega) oma_c1_h
  by_cases oma_c2_h : n ≤ 199
  · exact oma_c2 n (by omega) oma_c2_h
  exact oma_c3 n (by omega) (by omega)
