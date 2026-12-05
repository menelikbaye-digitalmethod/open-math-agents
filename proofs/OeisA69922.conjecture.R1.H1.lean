import OMAReductions.R_OeisA69922_conjecture_R1

-- Step OeisA69922.conjecture.R1.H1: hypothesis H1 of reduction OeisA69922.conjecture.R1
-- Credit: @dogaozden (original proof); this is a shorter version of it, where
-- auto-params check the side conditions of each case

theorem q {n : ℕ} (m : ℕ) (h1 : n ^ n ≤ m := by norm_num) (h2 : m ≤ n ^ n + n ^ 2 := by norm_num)
    (hp : m.Prime := by norm_num) :
    1 ≤ OeisA69922.a n := by
  unfold OeisA69922.a
  apply Finset.card_pos.2
  exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA69922_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  exacts [q 2, q 5, q 29, q 257, q 3137, q 46663, q 823547, q 16777259, q 387420499]
