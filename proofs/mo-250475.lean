import OMAStatements.S_mo_250475

namespace OMA_mo_250475_Aux

open MeasureTheory Set Filter

section Frullani

private lemma exp_neg_sub_exp_neg_mul_nonneg {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    0 ≤ (Real.exp (-t) - Real.exp (-((k : ℝ) * t))) / t := by
  have h1 : -((k : ℝ) * t) ≤ -t := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h1)) ht.le

private lemma one_sub_exp_neg_div_le_one {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-t)) / t ≤ 1 := by
  rw [div_le_one ht]
  linarith [Real.add_one_le_exp (-t)]

private lemma frullani_log (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) - Real.exp (-((k : ℝ) * t))) / t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-((k : ℝ) * t))) / t) = Real.log k := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨?_, by simp⟩
    have hzero : (fun t : ℝ => (Real.exp (-t) - Real.exp (-(((1 : ℕ) : ℝ) * t))) / t) = 0 := by
      ext t; simp
    rw [hzero]
    exact integrableOn_zero
  have hk_gt : (1 : ℝ) < k := by
    have : 1 < k := lt_of_le_of_ne hk (Ne.symm hk1)
    exact_mod_cast this
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioc (1 : ℝ) k)
  let g : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2 * p.1)
  have hg_meas : AEStronglyMeasurable g (μ.prod ν) := by
    have hcont : Continuous g := by fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1)) (μ.prod ν) := by
    have h1 : Integrable (fun t : ℝ => Real.exp (-t)) μ := integrableOn_exp_neg_Ioi 0
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    simpa using h1.mul_prod h2
  have hg_int : Integrable g (μ.prod ν) := by
    refine hbound_int.mono' hg_meas ?_
    have hmem : ∀ᵐ p ∂(μ.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ Ioc (1 : ℝ) k := by
      dsimp only [μ, ν]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have ht : 0 < p.1 := hp.1
    have hu : 1 ≤ p.2 := hp.2.1.le
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hinner_u : ∀ t : ℝ, 0 < t →
      (∫ u in Ioc (1 : ℝ) k, Real.exp (-u * t)) =
        (Real.exp (-t) - Real.exp (-((k : ℝ) * t))) / t := by
    intro t ht
    rw [← intervalIntegral.integral_of_le hk_gt.le]
    have hderiv : ∀ u ∈ uIcc (1 : ℝ) k,
        HasDerivAt (fun s : ℝ => -Real.exp (-s * t) / t) (Real.exp (-u * t)) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => -s * t) (-t) u := by
        simpa using ((hasDerivAt_id u).neg.mul_const t)
      have h2 := (Real.hasDerivAt_exp (-u * t)).comp u h1
      have h3 := (h2.neg).div_const t
      have hfn : (fun s : ℝ => -Real.exp (-s * t) / t) =
          (fun x => (-Real.exp ∘ fun s => -s * t) x / t) := by
        ext s; simp
      have hdv : Real.exp (-u * t) = -(Real.exp (-u * t) * -t) / t := by
        field_simp [ht.ne']
      rw [hfn, hdv]
      exact h3
    have hint : IntervalIntegrable (fun u : ℝ => Real.exp (-u * t)) volume 1 k :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [ht.ne']
    ring
  have houter_t : Integrable (fun t : ℝ => ∫ u in Ioc (1 : ℝ) k, Real.exp (-u * t)) μ :=
    hg_int.integral_prod_left
  have houter_eq : (fun t : ℝ => (Real.exp (-t) - Real.exp (-((k : ℝ) * t))) / t) =ᵐ[μ]
      (fun t : ℝ => ∫ u in Ioc (1 : ℝ) k, Real.exp (-u * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hinner_u t ht).symm
  refine ⟨houter_t.congr houter_eq.symm, ?_⟩
  rw [integral_congr_ae houter_eq]
  change (∫ t, ∫ u, g (t, u) ∂ν ∂μ) = Real.log k
  rw [integral_integral_swap hg_int]
  have hinner_t : ∀ u ∈ Ioc (1 : ℝ) k, (∫ t in Ioi (0 : ℝ), Real.exp (-u * t)) = u⁻¹ := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hmul : (∫ t in Ioi (0 : ℝ), Real.exp (-u * t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) := by
      congr 1; ext t; ring_nf
    rw [hmul, integral_comp_mul_left_Ioi (fun s => Real.exp (-s)) 0 hu_pos,
      mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]
  have heq_u : (fun u : ℝ => ∫ t, g (t, u) ∂μ) =ᵐ[ν] (fun u : ℝ => u⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hinner_t u hu
  rw [integral_congr_ae heq_u]
  change (∫ u in Ioc (1 : ℝ) k, u⁻¹) = Real.log k
  rw [← intervalIntegral.integral_of_le hk_gt.le,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans hk_gt)]
  simp

end Frullani

section SeriesFormula

private lemma summable_nat_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * z ^ (k + 1)) := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_of_nonneg hz0]
  have h0 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * z ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  simpa using (summable_nat_add_iff 1).mpr h0

private lemma tsum_alt_shift (a : ℝ) (ha : ‖a‖ < 1) :
    (∑' k : ℕ, (-a) ^ (k + 1)) = -a / (1 + a) := by
  have hnorm : ‖-a‖ < 1 := by simpa using ha
  have hsum : (∑' k : ℕ, (-a) ^ (k + 1)) = (-a) * ∑' k : ℕ, (-a) ^ k := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [hsum, tsum_geometric_of_norm_lt_one hnorm]
  ring

private lemma leibniz_series_eq_integral {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * x) *
      Real.log ((k + 1 : ℕ) : ℝ))
      (∫ t in Ioi (0 : ℝ),
        (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
          (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t)))) ∧
    IntegrableOn (fun t : ℝ =>
      (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
        (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t)))) (Ioi 0) := by
  set z : ℝ := Real.exp (-x)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let f : ℕ → ℝ → ℝ := fun k t =>
    (-1 : ℝ) ^ (k + 1) * z ^ (k + 1) *
      ((Real.exp (-t) - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) / t)
  have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Ioi 0) := fun k =>
    (frullani_log (k + 1) (by omega)).1.const_mul ((-1 : ℝ) ^ (k + 1) * z ^ (k + 1))
  have hf_val : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), f k t) =
      (-1 : ℝ) ^ (k + 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * x) * Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k
    dsimp only [f]
    rw [integral_const_mul, (frullani_log (k + 1) (by omega)).2]
    have hexp : z ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
  have hf_norm_val : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), ‖f k t‖) =
      z ^ (k + 1) * Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k
    have heq : (fun t => ‖f k t‖) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t => z ^ (k + 1) * ((Real.exp (-t) - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) / t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 ≤ (Real.exp (-t) - Real.exp (-(((k + 1 : ℕ) : ℝ) * t))) / t :=
        exp_neg_sub_exp_neg_mul_nonneg (k := k + 1) (by omega) ht
      simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hz0.le]
      rw [abs_of_nonneg hpos]
    rw [integral_congr_ae heq, integral_const_mul, (frullani_log (k + 1) (by omega)).2]
  have hsum_norm : Summable (fun k : ℕ => ∫ t in Ioi (0 : ℝ), ‖f k t‖) := by
    simp_rw [hf_norm_val]
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hz0.le _)
      (Real.log_nonneg (by norm_cast; omega))) (fun k => ?_)
      (summable_nat_mul_pow hz0.le hz1)
    have hlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [mul_comm (((k + 1 : ℕ) : ℝ)) (z ^ (k + 1))]
    exact mul_le_mul_of_nonneg_left hlog (pow_nonneg hz0.le _)
  have hhas := hasSum_integral_of_summable_integral_norm hf_int hsum_norm
  simp_rw [hf_val] at hhas
  have htsum_eq : (fun t : ℝ => ∑' k : ℕ, f k t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ =>
        (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
          (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht_pos
    have het1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have het0 : 0 < Real.exp (-t) := Real.exp_pos _
    have ha1 : ‖z‖ < 1 := by rwa [Real.norm_of_nonneg hz0.le]
    have ha2 : ‖z * Real.exp (-t)‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg hz0.le het0.le)]
      nlinarith
    have hs1 : Summable (fun k : ℕ => (-z) ^ (k + 1) * Real.exp (-t)) := by
      refine Summable.mul_right _ ?_
      have hn1 : ‖-z‖ < 1 := by rw [norm_neg]; exact ha1
      have := summable_geometric_of_norm_lt_one hn1
      exact (summable_nat_add_iff 1).mpr (by simpa using this)
    have hs2 : Summable (fun k : ℕ => (-(z * Real.exp (-t))) ^ (k + 1)) := by
      have hn2 : ‖-(z * Real.exp (-t))‖ < 1 := by rw [norm_neg]; exact ha2
      have := summable_geometric_of_norm_lt_one hn2
      exact (summable_nat_add_iff 1).mpr (by simpa using this)
    have hsplit : (fun k : ℕ => f k t) =
        fun k => t⁻¹ * ((-z) ^ (k + 1) * Real.exp (-t) - (-(z * Real.exp (-t))) ^ (k + 1)) := by
      ext k
      simp only [f]
      have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) = (Real.exp (-t)) ^ (k + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp, neg_eq_neg_one_mul z, neg_eq_neg_one_mul (z * Real.exp (-t)),
        mul_pow, mul_pow, mul_pow]
      ring
    rw [hsplit, tsum_mul_left, Summable.tsum_sub hs1 hs2, tsum_mul_right,
      tsum_alt_shift z ha1, tsum_alt_shift (z * Real.exp (-t)) ha2]
    have hz_sq : Real.exp (-2 * x) = z ^ 2 := by
      rw [show (-2 * x : ℝ) = ((2 : ℕ) : ℝ) * (-x) by ring, Real.exp_nat_mul]
    have h1z : 1 + z ≠ 0 := by linarith
    have h1zet : 1 + z * Real.exp (-t) ≠ 0 := by nlinarith
    rw [hz_sq]
    change t⁻¹ * (-z / (1 + z) * Real.exp (-t) - -(z * Real.exp (-t)) / (1 + z * Real.exp (-t))) =
      (z ^ 2 * Real.exp (-t) * (1 - Real.exp (-t))) / (t * (1 + z) * (1 + z * Real.exp (-t)))
    field_simp [ht0, h1z, h1zet]
    ring
  have hint_rhs : IntegrableOn (fun t : ℝ =>
      (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
        (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t)))) (Ioi 0) := by
    have hbound : IntegrableOn (fun t : ℝ =>
        (Real.exp (-2 * x) / (1 + Real.exp (-x))) * Real.exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    refine hbound.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have ht_pos : 0 < t := ht
      have h1 : 0 < 1 + Real.exp (-x) := by positivity
      have h2 : 0 < 1 + Real.exp (-x) * Real.exp (-t) := by positivity
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have het0 : 0 < Real.exp (-t) := Real.exp_pos _
      have hsub0 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hden1 : 1 ≤ 1 + Real.exp (-x) * Real.exp (-t) := by nlinarith
      have hpos_all : 0 ≤ (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
          (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t))) := by
        positivity
      rw [Real.norm_of_nonneg hpos_all]
      have h1 : (1 - Real.exp (-t)) / t ≤ 1 := one_sub_exp_neg_div_le_one ht_pos
      have h2 : (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
          (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t))) =
          (Real.exp (-2 * x) / (1 + Real.exp (-x))) * Real.exp (-t) *
            ((1 - Real.exp (-t)) / t) / (1 + Real.exp (-x) * Real.exp (-t)) := by
        have ht0 : t ≠ 0 := ne_of_gt ht_pos
        have h1x : 1 + Real.exp (-x) ≠ 0 := by positivity
        have h2x : 1 + Real.exp (-x) * Real.exp (-t) ≠ 0 := by positivity
        field_simp [ht0, h1x, h2x]
      rw [h2]
      have h3 : (Real.exp (-2 * x) / (1 + Real.exp (-x))) * Real.exp (-t) *
          ((1 - Real.exp (-t)) / t) / (1 + Real.exp (-x) * Real.exp (-t)) ≤
          (Real.exp (-2 * x) / (1 + Real.exp (-x))) * Real.exp (-t) * 1 / 1 := by
        gcongr
      simpa using h3
  rw [integral_congr_ae htsum_eq] at hhas
  exact ⟨hhas, hint_rhs⟩

end SeriesFormula

section Analyticity

private lemma norm_one_add_mul_exp_ge {vMax : ℝ} (hvMax : vMax < Real.pi)
    {w : ℂ} (hw : |w.im| ≤ vMax) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.sin (max (Real.pi / 2) vMax) ≤ ‖1 + (lam : ℂ) * Complex.exp (-w)‖ := by
  set θ₀ : ℝ := max (Real.pi / 2) vMax
  have hθ₀_ge : Real.pi / 2 ≤ θ₀ := le_max_left _ _
  have hθ₀_lt : θ₀ < Real.pi := max_lt (by linarith [Real.pi_pos]) hvMax
  have hsin_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ₀_lt
  have hsin_le_one : Real.sin θ₀ ≤ 1 := Real.sin_le_one θ₀
  set a : ℝ := lam * Real.exp (-w.re)
  have ha : 0 ≤ a := mul_nonneg hlam (Real.exp_pos _).le
  set θ : ℝ := -w.im
  have hθ : |θ| ≤ vMax := by simpa [θ] using hw
  have hnorm_sq : ‖1 + (lam : ℂ) * Complex.exp (-w)‖ ^ 2 =
      1 + 2 * a * Real.cos θ + a ^ 2 := by
    have hexp : Complex.exp (-w) = (Real.exp (-w.re) : ℂ) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
      have hw_eq : -w = ((-w.re : ℝ) : ℂ) + ((θ : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [θ]
      rw [hw_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    rw [hexp]
    have hre : (1 + (lam : ℂ) * ((Real.exp (-w.re) : ℂ) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I))).re = 1 + a * Real.cos θ := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, a]
      ring
    have him : (1 + (lam : ℂ) * ((Real.exp (-w.re) : ℂ) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I))).im = a * Real.sin θ := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, a]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsq_ge : Real.sin θ₀ ^ 2 ≤ ‖1 + (lam : ℂ) * Complex.exp (-w)‖ ^ 2 := by
    rw [hnorm_sq]
    by_cases hcos : 0 ≤ Real.cos θ
    · have h1 : 1 ≤ 1 + 2 * a * Real.cos θ + a ^ 2 := by nlinarith
      have h2 : Real.sin θ₀ ^ 2 ≤ 1 := by nlinarith
      exact h2.trans h1
    · push Not at hcos
      have h1 : Real.sin θ ^ 2 ≤ 1 + 2 * a * Real.cos θ + a ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (a + Real.cos θ)]
      have hpi2 : Real.pi / 2 < |θ| := by
        by_contra! hle
        have hcos_nonneg : 0 ≤ Real.cos θ := by
          rw [← Real.cos_abs]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ], hle⟩
        linarith
      have hle_θ₀ : |θ| ≤ θ₀ := hθ.trans (le_max_right _ _)
      have hsin_le : Real.sin θ₀ ≤ Real.sin |θ| := by
        have h1' : Real.pi - θ₀ ≤ Real.pi - |θ| := by linarith
        have h2' : Real.pi - |θ| ≤ Real.pi / 2 := by linarith
        have h3' : 0 ≤ Real.pi - θ₀ := by linarith
        rw [← Real.sin_pi_sub θ₀, ← Real.sin_pi_sub |θ|]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], h2'⟩ h1'
      have hsin_abs_sq : Real.sin |θ| ^ 2 = Real.sin θ ^ 2 := by
        rcases abs_choice θ with h | h <;> simp [h]
      have hsq' : Real.sin θ₀ ^ 2 ≤ Real.sin θ ^ 2 := by
        rw [← hsin_abs_sq]
        exact pow_le_pow_left₀ hsin_pos.le hsin_le 2
      exact hsq'.trans h1
  exact (sq_le_sq₀ hsin_pos.le (norm_nonneg _)).mp hsq_ge

private noncomputable def lIntegrand (w : ℂ) (t : ℝ) : ℂ :=
  (Complex.exp (-2 * w) * ((Real.exp (-t) * (1 - Real.exp (-t)) : ℝ) : ℂ)) /
    ((t : ℂ) * (1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)))

private noncomputable def lDerivNum (w : ℂ) (t : ℝ) : ℂ :=
  (-2 * Complex.exp (-2 * w)) *
      ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))) -
    Complex.exp (-2 * w) *
      ((-Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)) +
        (1 + Complex.exp (-w)) * (-Complex.exp (-w) * (Real.exp (-t) : ℂ)))

private noncomputable def lDerivDen (w : ℂ) (t : ℝ) : ℂ :=
  ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))) ^ 2

private noncomputable def lIntegrandDeriv (w : ℂ) (t : ℝ) : ℂ :=
  ((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ) * (lDerivNum w t / lDerivDen w t)

private lemma lIntegrand_eq_factor {w : ℂ} {t : ℝ} :
    lIntegrand w t =
      ((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ) *
        (Complex.exp (-2 * w) / ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)))) := by
  simp only [lIntegrand, div_eq_mul_inv, mul_inv]
  push_cast
  ring

private lemma hasDerivAt_lIntegrand {w : ℂ} (hw : |w.im| < Real.pi) {t : ℝ} (_ht : 0 < t) :
    HasDerivAt (fun z => lIntegrand z t) (lIntegrandDeriv w t) w := by
  have h_c0 : 0 < Real.sin (max (Real.pi / 2) |w.im|) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_max_of_lt_left (by positivity))
      (max_lt (by linarith [Real.pi_pos]) hw)
  have hne1 : 1 + Complex.exp (-w) ≠ 0 := by
    have h := norm_one_add_mul_exp_ge hw (le_refl |w.im|) zero_le_one
    rw [Complex.ofReal_one, one_mul] at h
    exact norm_pos_iff.mp (h_c0.trans_le h)
  have hne2 : 1 + Complex.exp (-w) * (Real.exp (-t) : ℂ) ≠ 0 := by
    have h := norm_one_add_mul_exp_ge hw (le_refl |w.im|) (Real.exp_pos (-t)).le
    rw [mul_comm (Complex.exp (-w))]
    exact norm_pos_iff.mp (h_c0.trans_le h)
  have hden_ne : (1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)) ≠ 0 :=
    mul_ne_zero hne1 hne2
  have h_exp1 : HasDerivAt (fun z => Complex.exp (-z)) (-Complex.exp (-w)) w := by
    have h := (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg
    simpa [Function.comp_def] using h
  have h_exp2 : HasDerivAt (fun z => Complex.exp (-2 * z)) (-2 * Complex.exp (-2 * w)) w := by
    have h1 : HasDerivAt (fun z : ℂ => -2 * z) (-2) w := by
      simpa using (hasDerivAt_id w).const_mul (-2 : ℂ)
    have h2 := (Complex.hasDerivAt_exp (-2 * w)).comp w h1
    simpa [Function.comp_def, mul_comm] using h2
  have h_f1 : HasDerivAt (fun z => 1 + Complex.exp (-z)) (-Complex.exp (-w)) w :=
    h_exp1.const_add (1 : ℂ)
  have h_f2 : HasDerivAt (fun z => 1 + Complex.exp (-z) * (Real.exp (-t) : ℂ))
      (-Complex.exp (-w) * (Real.exp (-t) : ℂ)) w :=
    (h_exp1.mul_const (Real.exp (-t) : ℂ)).const_add (1 : ℂ)
  have h_den := h_f1.mul h_f2
  have h_quot := h_exp2.div h_den hden_ne
  have h_mul := h_quot.const_mul ((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ)
  have hg : (fun z => lIntegrand z t) =
      (fun y => ((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ) *
        (((fun z => Complex.exp (-2 * z)) /
          ((fun z => 1 + Complex.exp (-z)) *
            fun z => 1 + Complex.exp (-z) * (Real.exp (-t) : ℂ))) y)) := by
    funext z
    exact lIntegrand_eq_factor
  have hgd : lIntegrandDeriv w t =
      ((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ) *
        ((-2 * Complex.exp (-2 * w) *
            ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))) -
          Complex.exp (-2 * w) *
            ((-Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)) +
              (1 + Complex.exp (-w)) * (-Complex.exp (-w) * (Real.exp (-t) : ℂ)))) /
          ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))) ^ 2) := by
    simp only [lIntegrandDeriv, lDerivNum, lDerivDen]
  rw [hg, hgd]
  exact h_mul

private lemma differentiableOn_leibnizContinuation :
    DifferentiableOn ℂ OMA.S_mo_250475.leibnizContinuation {w : ℂ | |w.im| < Real.pi} := by
  intro w₀ hw₀
  change |w₀.im| < Real.pi at hw₀
  set δ : ℝ := (Real.pi - |w₀.im|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set vMax : ℝ := (|w₀.im| + Real.pi) / 2
  have hvMax : vMax < Real.pi := by dsimp [vMax]; linarith
  have hvMax_ball : ∀ w ∈ Metric.ball w₀ δ, |w.im| ≤ vMax := by
    intro w hw
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      have := Complex.abs_im_le_norm (w - w₀)
      simpa [Complex.sub_im] using this
    have h2 : ‖w - w₀‖ < δ := mem_ball_iff_norm.mp hw
    have h3 : |w.im| ≤ |w₀.im| + |w.im - w₀.im| := by
      calc |w.im| = |(w.im - w₀.im) + w₀.im| := by ring_nf
        _ ≤ |w.im - w₀.im| + |w₀.im| := abs_add_le _ _
        _ = |w₀.im| + |w.im - w₀.im| := add_comm _ _
    dsimp [vMax, δ] at h2 ⊢
    linarith
  set θ₀ : ℝ := max (Real.pi / 2) vMax
  set c₀ : ℝ := Real.sin θ₀
  have hθ₀_lt : θ₀ < Real.pi := max_lt (by linarith [Real.pi_pos]) hvMax
  have hc₀_pos : 0 < c₀ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_max_of_lt_left (by positivity)) hθ₀_lt
  set M : ℝ := Real.exp (-w₀.re + δ)
  have hM_pos : 0 < M := Real.exp_pos _
  have hM_ball : ∀ w ∈ Metric.ball w₀ δ, ‖Complex.exp (-w)‖ ≤ M := by
    intro w hw
    rw [Complex.norm_exp, Complex.neg_re]
    have h1 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
      have := Complex.abs_re_le_norm (w - w₀)
      simpa [Complex.sub_re] using this
    have h2 : ‖w - w₀‖ < δ := mem_ball_iff_norm.mp hw
    have h3 : -w.re ≤ -w₀.re + δ := by linarith [(abs_le.mp (h1.trans h2.le)).1]
    exact Real.exp_le_exp.mpr h3
  have hden_ball : ∀ w ∈ Metric.ball w₀ δ, ∀ t : ℝ, 0 < t →
      c₀ ^ 2 ≤ ‖(1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))‖ := by
    intro w hw t _
    have h1 : c₀ ≤ ‖1 + Complex.exp (-w)‖ := by
      simpa using norm_one_add_mul_exp_ge hvMax (hvMax_ball w hw) zero_le_one
    have h2 : c₀ ≤ ‖1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)‖ := by
      rw [mul_comm (Complex.exp (-w))]
      exact norm_one_add_mul_exp_ge hvMax (hvMax_ball w hw) (Real.exp_pos (-t)).le
    rw [norm_mul]
    calc c₀ ^ 2 = c₀ * c₀ := by ring
      _ ≤ ‖1 + Complex.exp (-w)‖ * ‖1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)‖ :=
          mul_le_mul h1 h2 hc₀_pos.le (norm_nonneg _)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hcont_exp_c : Continuous fun t : ℝ => (Real.exp (-t) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have hmeas_all : ∀ w ∈ Metric.ball w₀ δ, AEStronglyMeasurable (lIntegrand w) μ := by
    intro w hw
    have hcont : ContinuousOn (lIntegrand w) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.div ?_ ?_ fun t ht => ?_
      · exact Continuous.continuousOn
          (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
      · exact Continuous.continuousOn
          ((Complex.continuous_ofReal.mul continuous_const).mul
            (continuous_const.add (continuous_const.mul hcont_exp_c)))
      · have ht_pos : 0 < t := ht
        have hne_t : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)
        have h1 : 1 + Complex.exp (-w) ≠ 0 := by
          have h := norm_one_add_mul_exp_ge hvMax (hvMax_ball w hw) zero_le_one
          rw [Complex.ofReal_one, one_mul] at h
          exact norm_pos_iff.mp (hc₀_pos.trans_le h)
        have h2 : 1 + Complex.exp (-w) * (Real.exp (-t) : ℂ) ≠ 0 := by
          have h := norm_one_add_mul_exp_ge hvMax (hvMax_ball w hw) (Real.exp_pos (-t)).le
          rw [mul_comm (Complex.exp (-w))]
          exact norm_pos_iff.mp (hc₀_pos.trans_le h)
        exact mul_ne_zero (mul_ne_zero hne_t h1) h2
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_meas : ∀ᶠ w in nhds w₀, AEStronglyMeasurable (lIntegrand w) μ :=
    eventually_of_mem (Metric.ball_mem_nhds w₀ hδ) hmeas_all
  have hF_int : Integrable (lIntegrand w₀) μ := by
    have hbound : Integrable (fun t : ℝ => (M ^ 2 / c₀ ^ 2) * Real.exp (-t)) μ :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    refine hbound.mono' (hmeas_all w₀ (Metric.mem_ball_self hδ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    rw [lIntegrand_eq_factor, norm_mul]
    have het0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hsub0 : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hk_le : ‖((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ)‖ ≤ Real.exp (-t) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg het0 hsub0) ht_pos.le)]
      calc Real.exp (-t) * (1 - Real.exp (-t)) / t
          = Real.exp (-t) * ((1 - Real.exp (-t)) / t) := by ring
        _ ≤ Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left (one_sub_exp_neg_div_le_one ht_pos) het0
        _ = Real.exp (-t) := mul_one _
    have hexp2 : ‖Complex.exp (-2 * w₀)‖ ≤ M ^ 2 := by
      have : Complex.exp (-2 * w₀) = (Complex.exp (-w₀)) ^ 2 := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [this, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM_ball w₀ (Metric.mem_ball_self hδ)) 2
    have hden := hden_ball w₀ (Metric.mem_ball_self hδ) t ht_pos
    have hquot : ‖Complex.exp (-2 * w₀) /
        ((1 + Complex.exp (-w₀)) * (1 + Complex.exp (-w₀) * (Real.exp (-t) : ℂ)))‖ ≤
        M ^ 2 / c₀ ^ 2 := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hexp2 (pow_pos hc₀_pos 2) hden
    calc ‖((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ)‖ *
          ‖Complex.exp (-2 * w₀) /
            ((1 + Complex.exp (-w₀)) * (1 + Complex.exp (-w₀) * (Real.exp (-t) : ℂ)))‖
        ≤ Real.exp (-t) * (M ^ 2 / c₀ ^ 2) :=
          mul_le_mul hk_le hquot (norm_nonneg _) het0
      _ = (M ^ 2 / c₀ ^ 2) * Real.exp (-t) := mul_comm _ _
  have hF'_meas : AEStronglyMeasurable (lIntegrandDeriv w₀) μ := by
    have hcont_k : ContinuousOn (fun t : ℝ => ((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ))
        (Ioi (0 : ℝ)) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => ne_of_gt ht
    have hcont_num : ContinuousOn (lDerivNum w₀) (Ioi (0 : ℝ)) := by
      unfold lDerivNum
      exact Continuous.continuousOn <|
        (continuous_const.mul (continuous_const.mul (continuous_const.add
          (continuous_const.mul hcont_exp_c)))).sub
        (continuous_const.mul ((continuous_const.mul (continuous_const.add
          (continuous_const.mul hcont_exp_c))).add
          (continuous_const.mul (continuous_const.mul hcont_exp_c))))
    have hcont_den : ContinuousOn (lDerivDen w₀) (Ioi (0 : ℝ)) := by
      unfold lDerivDen
      exact Continuous.continuousOn <|
        (continuous_const.mul (continuous_const.add (continuous_const.mul hcont_exp_c))).pow 2
    have hne_den : ∀ t ∈ Ioi (0 : ℝ), lDerivDen w₀ t ≠ 0 := by
      intro t _
      unfold lDerivDen
      have h1 : 1 + Complex.exp (-w₀) ≠ 0 := by
        have h := norm_one_add_mul_exp_ge hvMax (hvMax_ball w₀ (Metric.mem_ball_self hδ)) zero_le_one
        rw [Complex.ofReal_one, one_mul] at h
        exact norm_pos_iff.mp (hc₀_pos.trans_le h)
      have h2 : 1 + Complex.exp (-w₀) * (Real.exp (-t) : ℂ) ≠ 0 := by
        have h := norm_one_add_mul_exp_ge hvMax (hvMax_ball w₀ (Metric.mem_ball_self hδ))
          (Real.exp_pos (-t)).le
        rw [mul_comm (Complex.exp (-w₀))]
        exact norm_pos_iff.mp (hc₀_pos.trans_le h)
      exact pow_ne_zero 2 (mul_ne_zero h1 h2)
    have hcont : ContinuousOn (lIntegrandDeriv w₀) (Ioi (0 : ℝ)) :=
      hcont_k.mul (hcont_num.div hcont_den hne_den)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  set K_num : ℝ := 2 * M ^ 2 * ((1 + M) * (1 + M)) + M ^ 2 * (M * (1 + M) + (1 + M) * M)
  have hK_num : 0 ≤ K_num := by positivity
  let bound : ℝ → ℝ := fun t => (K_num / c₀ ^ 4) * Real.exp (-t)
  have hbound_int : Integrable bound μ := (integrableOn_exp_neg_Ioi 0).const_mul _
  have h_bound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖lIntegrandDeriv w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht_pos : 0 < t := ht
    have het0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have het1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsub0 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr het1
    have hk_le : ‖((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ)‖ ≤ Real.exp (-t) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg het0 hsub0) ht_pos.le)]
      calc Real.exp (-t) * (1 - Real.exp (-t)) / t
          = Real.exp (-t) * ((1 - Real.exp (-t)) / t) := by ring
        _ ≤ Real.exp (-t) * 1 := mul_le_mul_of_nonneg_left (one_sub_exp_neg_div_le_one ht_pos) het0
        _ = Real.exp (-t) := mul_one _
    have hMw : ‖Complex.exp (-w)‖ ≤ M := hM_ball w hw
    have hMw2 : ‖Complex.exp (-2 * w)‖ ≤ M ^ 2 := by
      have : Complex.exp (-2 * w) = (Complex.exp (-w)) ^ 2 := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [this, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hMw 2
    have h1w : ‖1 + Complex.exp (-w)‖ ≤ 1 + M := by
      calc ‖1 + Complex.exp (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-w)‖ := norm_add_le _ _
        _ ≤ 1 + M := by simp [hMw]
    have h2w : ‖1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)‖ ≤ 1 + M := by
      calc ‖1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)‖
          ≤ 1 + ‖Complex.exp (-w)‖ * ‖(Real.exp (-t) : ℂ)‖ := by
            simpa [norm_mul] using norm_add_le (1 : ℂ) (Complex.exp (-w) * (Real.exp (-t) : ℂ))
        _ ≤ 1 + M * 1 := by
            gcongr
            rw [Complex.norm_real, Real.norm_of_nonneg het0]; exact het1
        _ = 1 + M := by ring
    have h_et_norm : ‖-Complex.exp (-w) * (Real.exp (-t) : ℂ)‖ ≤ M := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg het0]
      calc ‖Complex.exp (-w)‖ * Real.exp (-t) ≤ M * 1 := mul_le_mul hMw het1 het0 hM_pos.le
        _ = M := mul_one _
    have hnum_le : ‖lDerivNum w t‖ ≤ K_num := by
      unfold lDerivNum
      have hsub := norm_sub_le
        ((-2 * Complex.exp (-2 * w)) *
          ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))))
        (Complex.exp (-2 * w) *
          ((-Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)) +
            (1 + Complex.exp (-w)) * (-Complex.exp (-w) * (Real.exp (-t) : ℂ))))
      have hadd := norm_add_le
        ((-Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)))
        ((1 + Complex.exp (-w)) * (-Complex.exp (-w) * (Real.exp (-t) : ℂ)))
      have h2exp : ‖(-2 : ℂ) * Complex.exp (-2 * w)‖ ≤ 2 * M ^ 2 := by
        rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left hMw2 zero_le_two
      have hneg : ‖-Complex.exp (-w)‖ ≤ M := by simpa using hMw
      have hterm1 : ‖(-2 * Complex.exp (-2 * w)) *
          ((1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)))‖ ≤
          2 * M ^ 2 * ((1 + M) * (1 + M)) := by
        rw [norm_mul, norm_mul (1 + Complex.exp (-w))]
        gcongr
      have hterm2 : ‖Complex.exp (-2 * w) *
          ((-Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)) +
            (1 + Complex.exp (-w)) * (-Complex.exp (-w) * (Real.exp (-t) : ℂ)))‖ ≤
          M ^ 2 * (M * (1 + M) + (1 + M) * M) := by
        rw [norm_mul]
        refine mul_le_mul hMw2 ?_ (norm_nonneg _) (by positivity)
        calc ‖(-Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)) +
              (1 + Complex.exp (-w)) * (-Complex.exp (-w) * (Real.exp (-t) : ℂ))‖
            ≤ ‖-Complex.exp (-w)‖ * ‖1 + Complex.exp (-w) * (Real.exp (-t) : ℂ)‖ +
              ‖1 + Complex.exp (-w)‖ * ‖-Complex.exp (-w) * (Real.exp (-t) : ℂ)‖ := by
                simpa [norm_mul] using hadd
          _ ≤ M * (1 + M) + (1 + M) * M := by gcongr
      exact hsub.trans (add_le_add hterm1 hterm2)
    have hden_ge : c₀ ^ 4 ≤ ‖lDerivDen w t‖ := by
      unfold lDerivDen
      rw [norm_pow]
      have h := hden_ball w hw t ht_pos
      calc c₀ ^ 4 = (c₀ ^ 2) ^ 2 := by ring
        _ ≤ ‖(1 + Complex.exp (-w)) * (1 + Complex.exp (-w) * (Real.exp (-t) : ℂ))‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
    rw [lIntegrandDeriv, norm_mul, norm_div]
    calc ‖((Real.exp (-t) * (1 - Real.exp (-t)) / t : ℝ) : ℂ)‖ * (‖lDerivNum w t‖ / ‖lDerivDen w t‖)
        ≤ Real.exp (-t) * (K_num / c₀ ^ 4) := by
          gcongr
      _ = bound t := by simp [bound, mul_comm]
  have h_diff : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ δ,
      HasDerivAt (fun z => lIntegrand z t) (lIntegrandDeriv w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have hw_im : |w.im| < Real.pi := (hvMax_ball w hw).trans_lt hvMax
    exact hasDerivAt_lIntegrand hw_im ht
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

end Analyticity

end OMA_mo_250475_Aux

theorem OMA.solution : type_of% @OMA.S_mo_250475.main := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hhas, _⟩ := OMA_mo_250475_Aux.leibniz_series_eq_integral hx
    have heq_c : OMA.S_mo_250475.leibnizContinuation (x : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
            (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t))) : ℝ) : ℂ) := by
      have heq_integrand : OMA.S_mo_250475.leibnizContinuation (x : ℂ) =
          ∫ t in Set.Ioi (0 : ℝ),
            (((Real.exp (-2 * x) * Real.exp (-t) * (1 - Real.exp (-t))) /
              (t * (1 + Real.exp (-x)) * (1 + Real.exp (-x) * Real.exp (-t))) : ℝ) : ℂ) := by
        unfold OMA.S_mo_250475.leibnizContinuation
        congr 1
        ext t
        have h1 : Complex.exp (-2 * (x : ℂ)) = (Real.exp (-2 * x) : ℂ) := by
          rw [show -2 * (x : ℂ) = ((-2 * x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
        have h2 : Complex.exp (-(x : ℂ)) = (Real.exp (-x) : ℂ) := by
          rw [← Complex.ofReal_neg, Complex.ofReal_exp]
        rw [h1, h2]
        push_cast
        ring
      rw [heq_integrand]
      exact integral_ofReal (𝕜 := ℂ)
    rw [heq_c, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hhas, rfl⟩
  · have hopen : IsOpen {w : ℂ | |w.im| < Real.pi} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact OMA_mo_250475_Aux.differentiableOn_leibnizContinuation.analyticOnNhd hopen
