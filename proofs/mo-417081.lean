import OMAStatements.S_mo_417081

open Complex Filter MeasureTheory OMA.S_mo_417081
open scoped Real FourierTransform Topology

theorem OMA.solution : type_of% @OMA.S_mo_417081.main := by
  intro τ hτ
  constructor
  · intro z
    simpa [kernel, jacobiTheta₂, jacobiTheta₂_term] using
      ((summable_jacobiTheta₂_term_iff z τ).2 hτ).hasSum
  rintro ⟨f, _, hf⟩
  let g := fun t : ℝ => exp (π * I * (t : ℂ)^2 * τ) * f t
  have transform (w : ℝ) : 𝓕 g w = jacobiTheta₂ (-w) τ := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← hf]
    apply integral_congr_ae
    filter_upwards with t
    simp only [g, kernel, smul_eq_mul, Complex.exp_add]
    push_cast
    ring_nf
  have per : Function.Periodic (fun x : ℝ => jacobiTheta₂ (x : ℂ) τ) 1 := by
    intro x
    simpa using jacobiTheta₂_add_left (x : ℂ) τ
  have vanish (x : ℝ) : jacobiTheta₂ x τ = 0 := by
    have lim := (Real.zero_at_infty_fourier g).mono_left atBot_le_cocompact
    have hseq : Tendsto (fun n : ℕ => -(x + (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have hconst : ∀ n : ℕ, 𝓕 g (-(x + (n : ℝ))) = jacobiTheta₂ x τ := by
      intro n
      rw [transform]
      simpa using (per.nat_mul n x)
    have hc : Tendsto (fun _ : ℕ => jacobiTheta₂ (x : ℂ) τ) atTop (𝓝 0) :=
      (lim.comp hseq).congr (fun n => hconst n)
    exact tendsto_nhds_unique tendsto_const_nhds hc
  let F := fun (n : ℤ) (x : ℝ) => jacobiTheta₂_term n x τ
  let b := fun n : ℤ => ‖jacobiTheta₂_term n 0 τ‖
  have hs : Summable b := ((summable_jacobiTheta₂_term_iff 0 τ).2 hτ).norm
  have hint : HasSum (fun n : ℤ => ∫ x : ℝ in 0..1, F n x)
      (∫ x : ℝ in 0..1, jacobiTheta₂ x τ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
    · intro n
      dsimp [F, jacobiTheta₂_term]
      fun_prop
    · intro n
      filter_upwards with x hx
      simp [F, b, norm_jacobiTheta₂_term]
    · exact ae_of_all _ fun _ _ => hs
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun x _ => ((summable_jacobiTheta₂_term_iff x τ).2 hτ).hasSum
  have hz : ∀ n : ℤ, n ≠ 0 → (∫ x : ℝ in 0..1, F n x) = 0 := by
    intro n hn
    simp only [F, jacobiTheta₂_term, Complex.exp_add, intervalIntegral.integral_mul_const]
    rw [integral_exp_mul_complex (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero) (by exact_mod_cast hn))]
    simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show (2 * (π : ℂ) * I * n) = n * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I]
    simp
  have heq := hint.tsum_eq
  rw [tsum_eq_single 0 hz] at heq
  simp [F, jacobiTheta₂_term, vanish] at heq
