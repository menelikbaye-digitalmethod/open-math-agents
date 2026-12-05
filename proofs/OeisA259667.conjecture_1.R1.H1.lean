import OMAReductions.R_OeisA259667_conjecture_1_R1

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1.H1 := by
  intro k hk
  simp at hk
  rcases hk with rfl | rfl | rfl <;>
    rw [OeisA259667.a, catalan_eq_centralBinom_div, Nat.centralBinom,
      Nat.choose_eq_factorial_div_factorial (by omega)] <;>
    decide +kernel
