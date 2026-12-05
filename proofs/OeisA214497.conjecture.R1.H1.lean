import OMAReductions.R_OeisA214497_conjecture_R1

-- Step OeisA214497.conjecture.R1.H1: hypothesis H1 of reduction OeisA214497.conjecture.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where
-- auto-params check the side conditions of each case

theorem q {n : ℕ} (k : ℕ) (hk : k < 3 ^ n := by norm_num)
    (h1 : ((3 ^ n - k) * 2 ^ n - 1).Prime := by norm_num)
    (h2 : ((3 ^ n - k) * 2 ^ n + 1).Prime := by norm_num) :
    (OeisA214497.a n).isSome := by
  unfold OeisA214497.a
  rw [List.find?_isSome]
  exact ⟨k, List.mem_range.2 hk, by simp [h1, h2]⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA214497_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  exacts [q 0, q 6, q 3, q 9, q 9, q 6, q 3, q 93, q 3, q 54, q 18]
