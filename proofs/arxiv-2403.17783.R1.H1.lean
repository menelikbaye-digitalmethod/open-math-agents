import OMAReductions.R_arxiv_2403_17783_R1

theorem OMA.solution : OMA.R_arxiv_2403_17783_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C, ?_⟩
  intro n hn G hG S x hS
  have h := hC n hn G hG S x hS
  set s := Nat.card (MulAction.stabilizer G x)
  have h' : ((S.card : ℝ)) ^ 2 ≤ (C : ℝ) * (s : ℝ) ^ 2 * (n : ℝ) := by
    exact_mod_cast h
  have h2 : (S.card : ℝ) ≤ Real.sqrt ((C : ℝ) * (s : ℝ) ^ 2 * (n : ℝ)) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt h')
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hCs0 : (0 : ℝ) ≤ (C : ℝ) * (s : ℝ) ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  rw [Real.sqrt_mul hCs0, Real.sqrt_mul hC0, Real.sqrt_sq hs0] at h2
  exact h2
