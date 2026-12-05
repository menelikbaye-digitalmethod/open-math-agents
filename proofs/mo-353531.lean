import OMAStatements.S_mo_353531

open OMA.S_mo_353531 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353531.main) := by
  intro h
  have ht := h (fun n t => Real.sin (n * t)) (fun _ => 0)
    (fun n => ⟨(Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn, 1, fun _ _ => Real.abs_sin_le_one _⟩)
    ⟨continuousOn_const, 0, fun _ _ => by simp⟩
    (fun lam hl => ⟨1, one_pos, fun n hn => by
      let a : ℂ := ⟨-lam, n⟩
      have hre : a.re < 0 := by simp [a, hl]
      have him : (∫ x : ℝ in Set.Ioi 0, Complex.exp (a * x)).im = ∫ x : ℝ in Set.Ioi 0, (Complex.exp (a * x)).im :=
        (integral_im (integrableOn_exp_mul_complex_Ioi hre 0)).symm
      have hlt : laplace (fun t => Real.sin (n * t)) lam = n / (lam ^ 2 + n ^ 2) := by
        simpa [laplace, Complex.exp_im, a, Complex.mul_re, Complex.mul_im, Complex.div_im, Complex.normSq_apply, sq, neg_div] using
          him.symm.trans (congrArg Complex.im (integral_exp_mul_complex_Ioi hre 0))
      have hp : 0 < (n : ℝ) := Nat.cast_pos.2 hn
      have hz0 : laplace (fun _ => (0 : ℝ)) lam = 0 := by simp [laplace]
      rw [hz0, sub_zero, hlt, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hp]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg lam]⟩)
    (Real.pi / 2) (by positivity)
  have hs : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 0) :=
    (ht.comp (tendsto_atTop_mono (fun k : ℕ => show k ≤ 4 * k + 1 by omega) tendsto_id)).congr fun k => by
      show Real.sin (((4 * k + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 1
      rw [show ((4 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + k * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  linarith [tendsto_nhds_unique hs tendsto_const_nhds]
