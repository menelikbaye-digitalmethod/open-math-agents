import OMAReductions.R_OeisA218585_conjecture_1_R1

-- Step OeisA218585.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA218585.conjecture_1.R1
-- Credit: @dogaozden (first proof); shorter proof: one prime term makes the sum positive, and
-- thirteen witnesses x cover every n in 2..300 other than 8.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R1.H1 := by
  intro n _ _ _
  suffices ∃ x ∈ [1, 2, 3, 5, 7, 9, 13, 14, 17, 19, 21, 31, 39],
      1 ≤ x ∧ x ≤ n / 2 ∧ (x ^ 2 + x * (n - x) + (n - x) ^ 2).Prime by
    obtain ⟨x, -, h⟩ := this
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.2 ⟨h.1, h.2.1⟩, by simp [h.2.2]⟩
  interval_cases n <;> first | omega | norm_num
