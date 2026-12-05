import OMAReductions.R_oeis_a352503_R1

-- Step oeis-a352503.R1.H1: hypothesis H1 of reduction oeis-a352503.R1
-- Credit: @josusanmartin
-- Explicit witnesses with w positive for each n from 1 to 200, found by search.

lemma oma_c1 : ∀ n : ℕ, 0 ≤ n → n ≤ 99 → (0 < n → ∃ w x y z t : ℕ, 0 < w ∧ n = w ^ 3 + 2 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3 + t ^ 6) := by
  intro n h1 h2
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨1, 0, 0, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 1, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 0, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 0, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 0, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 0, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 0, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 1, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 0, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 0, 0, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 2, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 1, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 0, 2, by norm_num, by norm_num⟩

lemma oma_c2 : ∀ n : ℕ, 100 ≤ n → n ≤ 199 → (0 < n → ∃ w x y z t : ℕ, 0 < w ∧ n = w ^ 3 + 2 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3 + t ^ 6) := by
  intro n h1 h2
  interval_cases n
  · intro _; exact ⟨1, 3, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 1, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 0, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 2, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨4, 0, 1, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 2, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 3, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 0, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 1, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 0, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 1, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 1, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 3, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 4, 0, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 3, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, 0, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 2, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 3, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 3, 2, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 0, 2, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 2, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 0, 3, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 3, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, 2, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 3, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 2, 1, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨4, 3, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 1, 3, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 4, 2, 0, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 3, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 0, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 2, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 0, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 3, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 3, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 3, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 0, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, 0, 3, 0, 2, by norm_num, by norm_num⟩

lemma oma_c3 : ∀ n : ℕ, 200 ≤ n → n ≤ 200 → (0 < n → ∃ w x y z t : ℕ, 0 < w ∧ n = w ^ 3 + 2 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3 + t ^ 6) := by
  intro n h1 h2
  interval_cases n
  · intro _; exact ⟨1, 0, 0, 3, 2, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a352503_R1.H1 := by
  intro n hn
  by_cases oma_c1_h : n ≤ 99
  · exact oma_c1 n (by omega) oma_c1_h
  by_cases oma_c2_h : n ≤ 199
  · exact oma_c2 n (by omega) oma_c2_h
  exact oma_c3 n (by omega) (by omega)
