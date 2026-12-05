import OMAReductions.R_OeisA232194_conjecture_1_R1

-- Step OeisA232194.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA232194.conjecture_1.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where
-- auto-params check the side conditions of each case

theorem q {n : ℕ} (x : ℕ) (h1 : 1 ≤ x := by norm_num) (h2 : x < n := by norm_num)
    (hp : (n * x + (n - x)).Prime := by norm_num) (hq : (n * (n - x) - x).Prime := by norm_num) :
    OeisA232194.a n > 0 := by
  unfold OeisA232194.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x, Finset.mem_Ico.2 ⟨h1, h2⟩, by dsimp only; rw [if_pos ⟨hp, hq⟩]; norm_num⟩

theorem OMA.solution : OMA.R_OeisA232194_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  exacts [q 1, q 1, q 2, q 1, q 1, q 3, q 1, q 1, q 2, q 1, q 4, q 3, q 2, q 1, q 5, q 5, q 6, q 9,
    q 1, q 1, q 3, q 19, q 3, q 5, q 1, q 9, q 3, q 7, q 1, q 9, q 2, q 13, q 2, q 1, q 4, q 3,
    q 4, q 1, q 5, q 1, q 9, q 3, q 1, q 21, q 2, q 13, q 1, q 3, q 1, q 7, q 5, q 1, q 1, q 5,
    q 1, q 3, q 3, q 19, q 9, q 5, q 10, q 9, q 2, q 1, q 4, q 23, q 1, q 9, q 12, q 7, q 12, q 5,
    q 16, q 7, q 9, q 5, q 10, q 17, q 2, q 15, q 8, q 1, q 3, q 15, q 1, q 3, q 14, q 1, q 12,
    q 27, q 2, q 15, q 9, q 5, q 1, q 9, q 8, q 3, q 17, q 77, q 13, q 9, q 4, q 9, q 9, q 5, q 3,
    q 21, q 2, q 25, q 2, q 29, q 1, q 51, q 14, q 9, q 6, q 7]
