import OMAStatements.S_arxiv_2404_13717

open OMA.S_arxiv_2404_13717 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  intro η
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    funext i
    fin_cases i <;> simp [R]
  · intro x
    funext i
    fin_cases i <;> simp [R, F]
  · intro x
    have hd : DifferentiableAt ℝ (H η) x := by
      unfold H
      fun_prop
    have hc : HasDerivAt (fun t : ℝ => x + t • F η x) (F η x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F η x)).const_add x
    have h1 : HasDerivAt (fun t : ℝ => H η (x + t • F η x)) (fderiv ℝ (H η) x (F η x)) 0 := by
      have := (show HasFDerivAt (H η) (fderiv ℝ (H η) x) (x + (0 : ℝ) • F η x) by
        simpa using hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hc
      exact this
    have h2 : HasDerivAt (fun t : ℝ => H η (x + t • F η x)) 0 0 := by
      have e : (fun t : ℝ => H η (x + t • F η x)) = fun t : ℝ =>
          H η x + (1 / 2 * x 1 ^ 2 - x 0 * x 1 ^ 2 - η / 2 * x 2 ^ 2 + x 2 *
            (-x 0 + η * x 2 + x 0 ^ 2) - 1 / 2 * x 3 ^ 2) * t ^ 2 +
            (-1 / 3 * x 1 ^ 3) * t ^ 3 := by
        funext t
        simp [H, F]
        ring
      rw [e]
      have key : ∀ c A B : ℝ, HasDerivAt (fun t : ℝ => c + A * t ^ 2 + B * t ^ 3) 0 0 := by
        intro c A B
        have := ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul A)).add
          ((hasDerivAt_pow 3 (0 : ℝ)).const_mul B)
        exact this.congr_deriv (by simp)
      exact key _ _ _
    exact h1.unique h2
  · intro x
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp [F] at h0 h1 h2 h3
      rw [h1] at h3
      have h4 : x 0 * (x 0 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · left
        funext i
        fin_cases i <;> simp [h0, h1, h2, h5]
      · right
        funext i
        fin_cases i <;> simp [h0, h1, h2] <;> linarith
    · rintro (h | h) <;> subst h <;> funext i <;> fin_cases i <;> simp [F]
  · simp [H]
  · simp [H]; norm_num
  · simp [H]; norm_num
