import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro β b hβ hb0 hs
  refine ⟨Real.exp β * ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ))),
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => by positivity), ?_⟩
  intro y hy0 hy1
  set C := Real.exp β * Real.exp (-β / y) with hC
  have key : ∀ n : ℕ, ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖ ≤
      C * (‖b n‖ * Real.exp (-(β * (n : ℝ)))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb0]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-(β * (n : ℝ)) / y) ≤ C * Real.exp (-(β * (n : ℝ))) := by
        rw [hC, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ht : 1 ≤ 1 / y := by rw [le_div_iff₀ hy0]; linarith
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hprod : 0 ≤ β * ((n : ℝ) - 1) * (1 / y - 1) :=
          mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
        have e1 : -(β * (n : ℝ)) / y = -(β * n) * (1 / y) := by ring
        have e2 : -β / y = -β * (1 / y) := by ring
        rw [e1, e2]
        nlinarith [hprod]
      calc ‖b n‖ * Real.exp (-(β * (n : ℝ)) / y)
          ≤ ‖b n‖ * (C * Real.exp (-(β * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
        _ = C * (‖b n‖ * Real.exp (-(β * (n : ℝ)))) := by ring
  have hsum : Summable (fun n : ℕ => ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) key (hs.mul_left C)
  calc ‖∑' n : ℕ, b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖
      ≤ ∑' n : ℕ, ‖b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, C * (‖b n‖ * Real.exp (-(β * (n : ℝ)))) :=
        Summable.tsum_le_tsum key hsum (hs.mul_left C)
    _ = C * ∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ))) := tsum_mul_left
    _ = Real.exp β * (∑' n : ℕ, ‖b n‖ * Real.exp (-(β * (n : ℝ)))) * Real.exp (-β / y) := by
        rw [hC]; ring
