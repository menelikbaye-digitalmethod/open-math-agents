import OMAReductions.R_OeisA231201_conjecture_R1

-- Step OeisA231201.conjecture.R1.H1: hypothesis H1 of reduction OeisA231201.conjecture.R1
-- Credit: @dogaozden (first proof); shorter proof: y = n - x is forced, so each n needs only a
-- witness x, and the nine values 1, 2, 3, 4, 5, 6, 11, 16, 20 cover every n in 2..60.

theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1.H1 := by
  intro n _ _
  suffices ∃ x ∈ [1, 2, 3, 4, 5, 6, 11, 16, 20], 0 < x ∧ x < n ∧ (2 ^ x + (n - x)).Prime by
    obtain ⟨x, -, a, b, c⟩ := this
    exact ⟨x, n - x, a, by omega, by omega, c⟩
  interval_cases n <;> norm_num
