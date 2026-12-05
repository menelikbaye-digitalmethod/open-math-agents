import OMAReductions.R_OeisA218656_conjecture_1_R1

-- Step OeisA218656.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA218656.conjecture_1.R1
-- Credit: @dogaozden (first proof); shorter proof: one prime term makes the sum positive, and
-- the seven witnesses x = 1, 2, 4, 7, 8, 32, 36 cover every n in 1..60.

theorem OMA.solution : OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  intro n _ _
  suffices ∃ x ∈ [1, 2, 4, 7, 8, 32, 36], 1 ≤ x ∧ x ≤ n ∧ (x ^ 4 + (2 * n + 1 - x) ^ 4).Prime by
    obtain ⟨x, -, h⟩ := this
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.2 ⟨h.1, h.2.1⟩, by simp [h.2.2]⟩
  interval_cases n <;> norm_num
