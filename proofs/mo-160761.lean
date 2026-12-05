import OMAStatements.S_mo_160761

open AddChar MeasureTheory Set Filter FourierTransform OMA.S_mo_160761
open scoped ContDiff SchwartzMap Topology

private theorem weight_integrable {s : ℝ} (hs : s < -(1 / 2)) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ s) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < -2 * s := by
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  simpa only [Real.norm_eq_abs, sq_abs, show -(-2 * s) / 2 = s by ring] using
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) h)

private theorem fourier_dilation (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (fun x : ℝ => r⁻¹ • f (x / r)) ξ = 𝓕 f (r * ξ) := by
  simp only [Real.fourier_real_eq]
  have heq : (fun x : ℝ => 𝐞 (-(x * ξ)) • (r⁻¹ • f (x / r))) =
      fun x : ℝ => r⁻¹ • (𝐞 (-((x / r) * (r * ξ))) • f (x / r)) := by
    funext x
    rw [show x / r * (r * ξ) = x * ξ by field_simp]
    exact smul_comm _ _ _
  rw [heq, integral_smul]
  let k (x : ℝ) : ℂ := 𝐞 (-(x * (r * ξ))) • f x
  change r⁻¹ • (∫ x : ℝ, k (x / r)) = ∫ x : ℝ, k x
  rw [Measure.integral_comp_div k r, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem schwartz_bound (g : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, ∀ x : ℝ, (1 + x ^ 2) * ‖g x‖ ^ 2 ≤ K := by
  let K₀ := SchwartzMap.seminorm ℂ 0 0 g
  let K₁ := SchwartzMap.seminorm ℂ 1 0 g
  refine ⟨K₀ ^ 2 + K₁ ^ 2, fun x => ?_⟩
  have h₀ : ‖g x‖ ≤ K₀ := SchwartzMap.norm_le_seminorm ℂ g x
  have h₁ : |x| * ‖g x‖ ≤ K₁ := by
    simpa only [Real.norm_eq_abs, pow_one] using SchwartzMap.norm_pow_mul_le_seminorm ℂ g 1 x
  rw [add_mul, one_mul, ← sq_abs x, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
    (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h₁ 2)

private theorem endpoint_bound (g : ℝ → ℂ) {K b r : ℝ}
    (hK : ∀ y : ℝ, (1 + y ^ 2) * ‖g y‖ ^ 2 ≤ K)
    (hb : 0 ≤ b) (hb' : b ≤ 2) (hr : 0 < r) (hr' : r ≤ 1) (x : ℝ) :
    r ^ b * ((1 + x ^ 2) ^ (-(1 / 2) : ℝ) * ‖g (r * x)‖ ^ 2) ≤
      K * (1 + x ^ 2) ^ (-(1 + b) / 2) := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 1 ≤ 1 + (r * x) ^ 2 := by nlinarith [sq_nonneg (r * x)]
  have hscale : r ^ 2 * (1 + x ^ 2) ≤ 1 + (r * x) ^ 2 := by
    have h := pow_le_pow_left₀ hr.le hr' 2
    linear_combination (norm := ring_nf) h <;> exact le_rfl
  have hpow : r ^ b * (1 + x ^ 2) ^ (b / 2) ≤ 1 + (r * x) ^ 2 := by
    calc
      _ = (r ^ 2 * (1 + x ^ 2)) ^ (b / 2) := by
        rw [Real.mul_rpow (by positivity) hx.le, ← Real.rpow_natCast_mul hr.le]
        rw [show (↑(2 : ℕ) : ℝ) * (b / 2) = b by push_cast; ring]
      _ ≤ (1 + (r * x) ^ 2) ^ (b / 2) := Real.rpow_le_rpow (by positivity) hscale (by positivity)
      _ ≤ _ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (show b / 2 ≤ 1 by linarith)
  calc
    _ = (r ^ b * (1 + x ^ 2) ^ (b / 2) * ‖g (r * x)‖ ^ 2) *
        (1 + x ^ 2) ^ (-(1 + b) / 2) := by
      rw [show (-(1 / 2) : ℝ) = b / 2 + -(1 + b) / 2 by ring, Real.rpow_add hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans (hK _)) (by positivity)

private theorem exists_bump :
    ∃ ρ : 𝓢(ℝ, ℂ), Function.support (ρ : ℝ → ℂ) ⊆ Metric.ball 0 (1 / 2) ∧
      (𝓕 ρ : 𝓢(ℝ, ℂ)) 0 = 1 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → ℂ := fun x => (bump.normed volume x : ℂ)
  have hsupp : Function.support f = Function.support (bump.normed volume) := by
    ext x
    simp [f, Function.mem_support]
  have hcompact : HasCompactSupport f := by
    unfold HasCompactSupport tsupport
    rw [hsupp]
    exact bump.hasCompactSupport_normed (μ := volume)
  have hsmooth : ContDiff ℝ ∞ f := by
    exact (Complex.ofRealCLM.contDiff.comp (bump.contDiff_normed (μ := volume)))
  refine ⟨hcompact.toSchwartzMap hsmooth, ?_, ?_⟩
  · change Function.support f ⊆ Metric.ball 0 (1 / 2)
    rw [hsupp, bump.support_normed_eq]
  · change 𝓕 f 0 = 1
    rw [Real.fourier_real_eq]
    simp only [mul_zero, neg_zero, map_zero_eq_one, one_smul]
    change (∫ x, (bump.normed volume x : ℂ)) = 1
    rw [integral_complex_ofReal (f := bump.normed volume), bump.integral_normed, Complex.ofReal_one]

theorem OMA.solution : type_of% @OMA.S_mo_160761.main := by
  intro s hs ⟨C, _, hestimate⟩
  obtain ⟨ρ, hsupport, hmass⟩ := exists_bump
  let g : 𝓢(ℝ, ℂ) := 𝓕 ρ
  obtain ⟨K, hdecay⟩ := schwartz_bound g
  let d : ℝ := -(1 / 2) - s
  let b : ℝ := min d 2
  have hd : 0 < d := sub_pos.mpr hs
  have hb : 0 < b := lt_min hd (by norm_num)
  have hbd : b ≤ d := min_le_left _ _
  have hb₂ : b ≤ 2 := min_le_right _ _
  let F (t r x : ℝ) := (1 + x ^ 2) ^ t * ‖g (r * x)‖ ^ 2
  let E (t r : ℝ) := ∫ x, F t r x
  have hF_nonneg (t r x : ℝ) : 0 ≤ F t r x := by
    dsimp [F]
    positivity
  have hweight (t : ℝ) : Continuous (fun x : ℝ => (1 + x ^ 2) ^ t) := by
    refine (continuous_const.add (continuous_id.pow 2)).rpow_const fun x => Or.inl ?_
    change 1 + x ^ 2 ≠ 0
    positivity
  have hF_continuous (t r : ℝ) : Continuous (F t r) := by
    have hg := g.continuous
    unfold F
    exact (hweight t).mul
      ((hg.comp (continuous_const.mul continuous_id)).norm.pow 2)
  -- The squared norm of order s tends to the squared norm of the delta mass.
  let L : ℝ := ∫ x : ℝ, (1 + x ^ 2) ^ s
  have hL : 0 < L := by
    apply integral_pos_of_integrable_nonneg_nonzero
    · exact hweight s
    · exact weight_integrable hs
    · intro x
      positivity
    · exact show (1 + (0 : ℝ) ^ 2) ^ s ≠ 0 by positivity
  have htend : Tendsto (E s) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    unfold E L
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => K * (1 + x ^ 2) ^ s)
    · exact Eventually.of_forall fun r => (hF_continuous s r).aestronglyMeasurable
    · refine Eventually.of_forall fun r => ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg s r x)]
      have h : ‖g (r * x)‖ ^ 2 ≤ K := by
        calc
          _ ≤ (1 + (r * x) ^ 2) * ‖g (r * x)‖ ^ 2 := by
            nlinarith [mul_nonneg (sq_nonneg (r * x)) (sq_nonneg ‖g (r * x)‖)]
          _ ≤ _ := hdecay _
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_comm _ _)
    · exact (weight_integrable hs).const_mul K
    · refine ae_of_all _ fun x => ?_
      have h : Continuous (fun r : ℝ => F s r x) := by
        have hg := g.continuous
        unfold F
        exact continuous_const.mul ((hg.comp (continuous_id.mul continuous_const)).norm.pow 2)
      have hzero : F s 0 x = (1 + x ^ 2) ^ s := by simp [F, g, hmass]
      rw [← hzero]
      exact h.continuousAt.continuousWithinAt
  -- Multiplying the endpoint energy by r ^ b gives a uniform integral bound.
  let B : ℝ := ∫ x : ℝ, K * (1 + x ^ 2) ^ (-(1 + b) / 2)
  have hBint : Integrable (fun x : ℝ => K * (1 + x ^ 2) ^ (-(1 + b) / 2)) :=
    (weight_integrable (by linarith)).const_mul K
  have hupper {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
      r ^ b * E (-(1 / 2)) r ≤ B := by
    have hdom (x : ℝ) := endpoint_bound (g : ℝ → ℂ) hdecay hb.le hb₂ hr hr' x
    have hscaled : Integrable (fun x => r ^ b * F (-(1 / 2)) r x) := by
      refine hBint.mono' ((hF_continuous _ _).const_mul _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hF_nonneg _ _ _))]
      exact hdom x
    unfold E B
    rw [← integral_const_mul]
    exact integral_mono hscaled hBint hdom
  have hsquared {r : ℝ} (hr : 0 < r) :
      E s r ≤ (r ^ d * C) ^ 2 * E (-(1 / 2)) r := by
    let w : ℝ → ℂ := fun x => r⁻¹ • ρ (x / r)
    have hw : ContDiff ℝ ∞ w := ((ρ.smooth ⊤).comp (contDiff_id.div_const r)).const_smul _
    have hws : tsupport w ⊆ Ioo (-r) r := by
      refine (closure_minimal ?_ (isClosed_Icc (a := -(r / 2)) (b := r / 2))).trans ?_
      · intro x hx
        have hx' : x / r ∈ Function.support (ρ : ℝ → ℂ) := by
          change ρ (x / r) ≠ 0
          intro h
          exact hx (by simp [w, h])
        have hx'' := hsupport hx'
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hr, div_lt_iff₀ hr] at hx''
        have h := abs_lt.mp hx''
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnorm (t : ℝ) : sobolevNorm t w = Real.sqrt (E t r) := by
      unfold sobolevNorm E F
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x =>
        congrArg (fun z : ℂ => (1 + x ^ 2) ^ t * ‖z‖ ^ 2)
          (fourier_dilation (ρ : ℝ → ℂ) hr x)
    have hi := hestimate r hr w hw hws
    rw [hnorm, hnorm] at hi
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg (hF_nonneg _ _)),
      Real.sq_sqrt (integral_nonneg (hF_nonneg _ _))] at hsq
    exact hsq
  have hsmall : Tendsto (fun r : ℝ => r ^ (2 * d - b) * (C ^ 2 * B))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpos : 0 < 2 * d - b := by linarith
    have hc : ContinuousAt (fun r : ℝ => r ^ (2 * d - b)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr hpos.le)
    simpa only [Real.zero_rpow hpos.ne', zero_mul] using
      hc.continuousWithinAt.tendsto.mul_const (C ^ 2 * B)
  have hle : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), E s r ≤ r ^ (2 * d - b) * (C ^ 2 * B) := by
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hrle : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
    filter_upwards [hrpos, hrle] with r hr hr'
    calc
      E s r ≤ (r ^ d * C) ^ 2 * E (-(1 / 2)) r := hsquared hr
      _ = r ^ (2 * d - b) * (C ^ 2 * (r ^ b * E (-(1 / 2)) r)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hr.le]
        rw [show d * (2 : ℕ) = (2 * d - b) + b by push_cast; ring, Real.rpow_add hr]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hupper hr hr') (sq_nonneg _)) (by positivity)
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto htend hsmall hle)) hL
