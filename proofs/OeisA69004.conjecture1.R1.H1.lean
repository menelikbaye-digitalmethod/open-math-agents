import OMAReductions.R_OeisA69004_conjecture1_R1

-- Step OeisA69004.conjecture1.R1.H1: hypothesis H1 of reduction OeisA69004.conjecture1.R1
-- Credit: @dogaozden (first proof); shorter proof: one prime term makes the sum positive, and
-- seventeen witnesses s cover every n in 2..300.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA69004_conjecture1_R1.H1 := by
  intro n _ _
  suffices ∃ s ∈ [1, 2, 3, 4, 5, 7, 10, 13, 17, 18, 22, 26, 29, 35, 40, 56, 85],
      1 ≤ s ∧ s < n ∧ (n ^ 2 + s ^ 2).Prime by
    obtain ⟨s, -, h⟩ := this
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨s, Finset.mem_Ico.2 ⟨h.1, h.2.1⟩, by simp [h.2.2]⟩
  interval_cases n <;> norm_num
