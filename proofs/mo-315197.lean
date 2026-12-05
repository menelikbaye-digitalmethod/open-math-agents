import OMAStatements.S_mo_315197

-- Problem: Approximation of half-integers modified Bessel function of the second kind
-- Upstream: formal-conjectures statements/mo-315197.lean:0 (declaration OMA.S_mo_315197.main)
-- Credit: @joaonevess
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Adapted from João Neves's Apache-2.0 proof at commit fe143e5.
-- https://github.com/lefttosolve2/open-math-agents/pull/105685

namespace BesselAux

open OMA.S_mo_315197
open Real Filter MeasureTheory Set
open scoped Topology Asymptotics

noncomputable def remainder (w : ℝ) := exp w - 1 - w

lemma remainder_nonneg (w : ℝ) : 0 ≤ remainder w := by
  unfold remainder
  linarith [add_one_le_exp w]
lemma remainder_lower {w : ℝ} (hw : -2 ≤ w) : w ^ 2 / 16 ≤ remainder w := by
  by_cases hw₀ : 0 ≤ w
  · unfold remainder
    linarith [quadratic_le_exp_of_nonneg hw₀, sq_nonneg w]
  · have hmul : (1 - w / 2) * exp (w / 2) ≤ 1 := by
      calc
        _ ≤ exp (-(w / 2)) * exp (w / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-(w / 2))]) (exp_pos _).le
        _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have hquarter : exp (w / 2) ≤ 1 + w / 4 := by
      by_contra! h
      have h₁ := mul_lt_mul_of_pos_left h (show 0 < 1 - w / 2 by linarith)
      have h₂ : 1 ≤ (1 - w / 2) * (1 + w / 4) := by
        nlinarith [mul_nonneg (show 0 ≤ -w by linarith) (show 0 ≤ w + 2 by linarith)]
      linarith
    have hs : w ^ 2 / 16 ≤ (1 - exp (w / 2)) ^ 2 := by
      have h₁ : 0 ≤ -(w / 4) := by linarith
      have h₂ : -(w / 4) ≤ 1 - exp (w / 2) := by linarith
      nlinarith [pow_le_pow_left₀ h₁ h₂ 2]
    have hsplit : remainder w = 2 * remainder (w / 2) + (1 - exp (w / 2)) ^ 2 := by
      unfold remainder
      rw [show w = w / 2 + w / 2 by ring, exp_add]
      ring_nf
    linarith [remainder_nonneg (w / 2)]
lemma remainder_limit :
    Tendsto (fun w : ℝ => remainder w / w ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h : (fun w : ℝ => remainder w - w ^ 2 / 2) =o[𝓝 0] (fun w => w ^ 2) := by
    convert Real.exp_sub_sum_range_succ_isLittleO_pow 2 using 1
    ext w
    norm_num [remainder, Finset.sum_range_succ]
    ring
  have h' : Tendsto (fun w : ℝ => (remainder w - w ^ 2 / 2) / w ^ 2)
      (𝓝[≠] 0) (𝓝 0) := h.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h'
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := by simpa using hw
  field_simp
  ring
lemma radius_pos {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 < radius a y := by
  unfold radius
  positivity

lemma le_radius (a y : ℝ) : y ≤ radius a y := by
  exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])

lemma radius_tendsto (a : ℝ) : Tendsto (radius a) atTop atTop :=
  tendsto_atTop_mono (le_radius a) tendsto_id
lemma radius_sub_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y => radius a y - y) atTop (𝓝 0) := by
  have h := (radius_tendsto a).atTop_add_atTop tendsto_id
  have hl : Tendsto (fun y => a ^ 2 / (radius a y + y)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop h
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have hp : 0 < radius a y + y := add_pos_of_pos_of_nonneg (radius_pos ha y) hy
  have hs : (radius a y) ^ 2 = a ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  rw [div_eq_iff hp.ne']
  nlinarith
lemma saddle_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (saddle a) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_id.atTop_div_const ha).eventually_ge_atTop (sinh b)] with y hy
  change b ≤ arsinh (y / a)
  exact sinh_le_sinh.mp (by simpa using hy)
lemma cosh_saddle {a : ℝ} (ha : 0 < a) (y : ℝ) :
    a * cosh (saddle a y) = radius a y := by
  have he : a ^ 2 + y ^ 2 = a ^ 2 * (1 + (y / a) ^ 2) := by
    field_simp
  rw [radius, he, sqrt_mul (sq_nonneg a), sqrt_sq ha.le, saddle, cosh_arsinh]

noncomputable def exponentLoss (a y w : ℝ) :=
  (radius a y + y) / 2 * remainder w + (radius a y - y) / 2 * remainder (-w)
lemma exponentLoss_eq {a : ℝ} (ha : 0 < a) (y w : ℝ) :
    exponentLoss a y w =
      a * cosh (saddle a y + w) - radius a y - y * w := by
  rw [cosh_add]
  have hb : a * sinh (saddle a y) = y := by
    rw [saddle, sinh_arsinh]
    field_simp
  have he : a * (cosh (saddle a y) * cosh w + sinh (saddle a y) * sinh w) =
      radius a y * cosh w + y * sinh w := by rw [mul_add, ← mul_assoc, cosh_saddle ha, ← mul_assoc, hb]
  rw [he, cosh_eq, sinh_eq]
  unfold exponentLoss remainder
  ring
/-- An eventual exponential envelope after the saddle-point rescaling. -/
lemma exponentLoss_bound {a y : ℝ} (hy : 1 ≤ y) (u : ℝ) :
    (|u| - 1) / 32 ≤ exponentLoss a y (u / sqrt (radius a y)) := by
  let r := radius a y
  let q := sqrt r
  let w := u / q
  have hr : 1 ≤ r := hy.trans (le_radius a y)
  have hq : 1 ≤ q := one_le_sqrt.mpr hr
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hqr : q ^ 2 = r := sq_sqrt (by linarith)
  have hqw : q * w = u := by dsimp [w]; field_simp
  have hbase : r / 2 * remainder w ≤ exponentLoss a y w := by
    unfold exponentLoss
    have hn := mul_nonneg (show 0 ≤ (radius a y - y) / 2 by linarith [le_radius a y])
      (remainder_nonneg (-w))
    have hny := mul_nonneg (show 0 ≤ y / 2 by linarith) (remainder_nonneg w)
    dsimp [r]
    nlinarith
  change (|u| - 1) / 32 ≤ exponentLoss a y w
  apply le_trans _ hbase
  by_cases hw : -2 ≤ w
  · have hscaled := mul_le_mul_of_nonneg_left (remainder_lower hw) (show 0 ≤ r / 2 by linarith)
    have hsq : r * w ^ 2 = u ^ 2 := by rw [← hqr, ← mul_pow, hqw]
    have habs : |u| - 1 ≤ u ^ 2 := by nlinarith [sq_nonneg (|u| - 1 / 2), sq_abs u]
    nlinarith
  · have hwneg : w < -2 := lt_of_not_ge hw
    have hu : u < 0 := hqw ▸ mul_neg_of_pos_of_neg hq₀ (by linarith)
    have hscaled : r / 2 * (-w / 2) ≤ r / 2 * remainder w := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      unfold remainder
      linarith [exp_pos w]
    have hl : -(r * w) = q * (-u) := by rw [← hqr, sq, mul_assoc, hqw]; ring
    have hsmall := mul_le_mul_of_nonneg_right hq (show 0 ≤ -u by linarith)
    rw [abs_of_neg hu]
    nlinarith
lemma shift_tendsto (a u : ℝ) :
    Tendsto (fun y => u / sqrt (radius a y)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (radius_tendsto a))
lemma scaled_remainder {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun y => radius a y * remainder (u / sqrt (radius a y))) atTop (𝓝 (u ^ 2 / 2)) := by
  by_cases hu : u = 0
  · simp [hu, remainder]
  have h : Tendsto (fun y => u / sqrt (radius a y)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨shift_tendsto a u, ?_⟩
    exact Eventually.of_forall fun y => Set.mem_compl_singleton_iff.mpr
      (div_ne_zero hu (sqrt_pos.mpr (radius_pos ha y)).ne')
  have hlim := (tendsto_const_nhds (x := u ^ 2)).mul (remainder_limit.comp h)
  refine (show Tendsto _ atTop (𝓝 (u ^ 2 / 2)) by simpa [div_eq_mul_inv] using hlim).congr ?_
  intro y
  have hq : 0 < sqrt (radius a y) := sqrt_pos.mpr (radius_pos ha y)
  field_simp
  rw [sq_sqrt (radius_pos ha y).le]
  ring
lemma exponentLoss_tendsto {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun y => exponentLoss a y (u / sqrt (radius a y))) atTop (𝓝 (u ^ 2 / 2)) := by
  have hp := shift_tendsto a u
  have hc : Continuous remainder := by unfold remainder; fun_prop
  have hm : Tendsto (fun y => remainder (-(u / sqrt (radius a y)))) atTop (𝓝 (remainder 0)) := by
    exact (hc.tendsto 0).comp (by simpa using hp.neg)
  have h₁ := ((radius_sub_tendsto ha).div_const 2).mul
    (hm.sub ((hc.tendsto 0).comp hp))
  have h₂ := (scaled_remainder ha u).add h₁
  refine (show Tendsto _ atTop (𝓝 (u ^ 2 / 2)) by simpa using h₂).congr ?_
  intro y
  unfold exponentLoss
  ring
noncomputable def kernel (a y u : ℝ) : ℝ :=
  (Ioi (-(saddle a y * sqrt (radius a y)))).indicator
    (fun v => exp (-exponentLoss a y (v / sqrt (radius a y))) *
      (1 + exp (-2 * y * (saddle a y + v / sqrt (radius a y))))) u

noncomputable def envelope (u : ℝ) : ℝ := (2 * exp (1 / 32)) * exp (-(|u| / 32))
lemma kernel_bound {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) (u : ℝ) :
    ‖kernel a y u‖ ≤ envelope u := by
  unfold kernel
  by_cases h : u ∈ Ioi (-(saddle a y * sqrt (radius a y)))
  · rw [indicator_of_mem h]
    have hq : 0 < sqrt (radius a y) := sqrt_pos.mpr (radius_pos ha y)
    have ht : 0 < saddle a y + u / sqrt (radius a y) := by
      change -(saddle a y * sqrt (radius a y)) < u at h
      have hh := (lt_div_iff₀ hq).mpr (show -saddle a y * sqrt (radius a y) < u by simpa using h)
      linarith
    have he : exp (-2 * y * (saddle a y + u / sqrt (radius a y))) ≤ 1 := by
      rw [← exp_zero, exp_le_exp]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hf : exp (-exponentLoss a y (u / sqrt (radius a y))) ≤
        exp (1 / 32) * exp (-(|u| / 32)) := by
      rw [← exp_add, exp_le_exp]
      linarith [exponentLoss_bound (a := a) hy u]
    calc
      _ ≤ (exp (1 / 32) * exp (-(|u| / 32))) * 2 :=
        mul_le_mul hf (by linarith) (by positivity) (by positivity)
      _ = _ := by unfold envelope; ring
  · rw [indicator_of_notMem h, norm_zero]
    unfold envelope
    positivity
lemma envelope_integrable : Integrable envelope := by
  unfold envelope
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic (a := 1 / 32) (by norm_num) 0).congr_fun ?_ measurableSet_Iic
    intro u hu
    dsimp
    rw [abs_of_nonpos (mem_Iic.mp hu)]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (a := -(1 / 32)) (by norm_num) 0).congr_fun ?_ measurableSet_Ioi
    intro u hu
    dsimp
    rw [abs_of_pos (mem_Ioi.mp hu)]
    congr 1
    ring
lemma kernel_measurable (a y : ℝ) : Measurable (kernel a y) := by
  unfold kernel
  apply Measurable.indicator _ measurableSet_Ioi
  unfold exponentLoss remainder
  fun_prop
lemma kernel_tendsto {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun y => kernel a y u) atTop (𝓝 (exp (-(1 / 2) * u ^ 2))) := by
  have hs := saddle_tendsto ha
  have hsqrt := tendsto_sqrt_atTop.comp (radius_tendsto a)
  have hmember : ∀ᶠ y in atTop, u ∈ Ioi (-(saddle a y * sqrt (radius a y))) := by
    filter_upwards [(hs.atTop_mul_atTop₀ hsqrt).eventually_gt_atTop (-u)] with y hy
    change -(saddle a y * sqrt (radius a y)) < u
    change -u < saddle a y * sqrt (radius a y) at hy
    linarith
  have ht : Tendsto (fun y => saddle a y + u / sqrt (radius a y)) atTop atTop :=
    by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [hs.eventually_ge_atTop (b + 1),
        (shift_tendsto a u).eventually (le_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with y hy hw
      change -1 ≤ u / sqrt (radius a y) at hw
      linarith
  have ht' := (tendsto_id.atTop_mul_atTop₀ ht).const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
  have hsmall : Tendsto (fun y => exp (-2 * y * (saddle a y + u / sqrt (radius a y))))
      atTop (𝓝 0) := by
    convert tendsto_exp_atBot.comp ht' using 1
    ext y
    simp only [Function.comp_def, id_eq]
    congr 1
    ring
  have he := (exponentLoss_tendsto ha u).neg.rexp
  have hp := he.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hsmall)
  have hlim : Tendsto (fun y => exp (-exponentLoss a y (u / sqrt (radius a y))) *
      (1 + exp (-2 * y * (saddle a y + u / sqrt (radius a y)))))
      atTop (𝓝 (exp (-(1 / 2) * u ^ 2))) := by
    simpa [show -(u ^ 2 / 2) = -(1 / 2) * u ^ 2 by ring] using hp
  refine hlim.congr' ?_
  filter_upwards [hmember] with y hy
  unfold kernel
  rw [indicator_of_mem hy]
/-- Dominated convergence gives the full Gaussian normalization. -/
lemma kernel_integral_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y => ∫ u, kernel a y u) atTop (𝓝 (sqrt (π / (1 / 2)))) := by
  rw [← integral_gaussian (1 / 2)]
  refine tendsto_integral_filter_of_dominated_convergence envelope
    (Eventually.of_forall fun y => (kernel_measurable a y).aestronglyMeasurable)
    ?_ envelope_integrable (ae_of_all _ (kernel_tendsto ha))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  exact ae_of_all _ (kernel_bound ha hy)
lemma affine_integral (g : ℝ → ℝ) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ t in Ioi (0 : ℝ), g t) = q⁻¹ * ∫ u in Ioi (-(s * q)), g (s + u / q) := by
  let f (u : ℝ) := s + u / q
  have h_image : f '' Ioi (-(s * q)) = Ioi (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h := (lt_div_iff₀ hq).mpr (show -s * q < u by simpa [neg_mul] using hu)
      change 0 < s + u / q
      linarith
    · intro ht
      refine ⟨(t - s) * q, ?_, ?_⟩
      · change -(s * q) < (t - s) * q
        have : 0 < t * q := mul_pos ht hq
        linarith
      · dsimp [f]
        field_simp
        ring
  have hf (u : ℝ) : HasDerivAt f q⁻¹ u := by
    simp only [f, div_eq_mul_inv]
    simpa using (((hasDerivAt_id u).mul_const q⁻¹).const_add s)
  have hinj : Function.Injective f := by
    intro u v h
    change s + u / q = s + v / q at h
    exact (div_left_inj' hq.ne').mp (add_left_cancel h)
  have h := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := -(s * q))) (fun u _ => (hf u).hasDerivWithinAt) hinj.injOn g
  rw [h_image] at h
  simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hq), integral_const_mul, f] using h
noncomputable def factor (a y : ℝ) := exp (-radius a y + y * saddle a y) / (2 * sqrt (radius a y))
lemma bessel_eq {a : ℝ} (ha : 0 < a) (y : ℝ) :
    besselK a y = factor a y * ∫ u, kernel a y u := by
  let r := radius a y
  let s := saddle a y
  let q := sqrt r
  let g (t : ℝ) := exp (-a * cosh t) * cosh (y * t)
  have hq : 0 < q := sqrt_pos.mpr (radius_pos ha y)
  change (∫ t in Ioi (0 : ℝ), g t) = _
  rw [affine_integral g s hq]
  unfold factor kernel
  rw [integral_indicator measurableSet_Ioi]
  change q⁻¹ * (∫ u in Ioi (-(s * q)), g (s + u / q)) =
    exp (-r + y * s) / (2 * q) *
      ∫ u in Ioi (-(s * q)), exp (-exponentLoss a y (u / q)) *
        (1 + exp (-2 * y * (s + u / q)))
  have hf (u : ℝ) :
      g (s + u / q) = (exp (-r + y * s) / 2) *
        (exp (-exponentLoss a y (u / q)) * (1 + exp (-2 * y * (s + u / q)))) := by
    let t := s + u / q
    have hexp : exp (-a * cosh t) * exp (y * t) =
        exp (-r + y * s) * exp (-exponentLoss a y (u / q)) := by
      rw [← exp_add, ← exp_add, exponentLoss_eq ha]
      congr 1
      dsimp [t, r, s]
      ring
    have hcosh : cosh (y * t) = exp (y * t) / 2 * (1 + exp (-2 * y * t)) := by
      rw [cosh_eq]
      have h : exp (y * t) * exp (-2 * y * t) = exp (-(y * t)) := by
        rw [← exp_add]
        congr 1
        ring
      calc
        _ = (exp (y * t) + exp (y * t) * exp (-2 * y * t)) / 2 := by rw [h]
        _ = _ := by ring
    change g t = (exp (-r + y * s) / 2) *
      (exp (-exponentLoss a y (u / q)) * (1 + exp (-2 * y * t)))
    unfold g
    rw [hcosh, ← mul_assoc, ← mul_div_assoc, hexp]
    ring
  simp_rw [hf, integral_const_mul]
  ring
lemma erf_tendsto : Tendsto erf atTop (𝓝 1) := by
  unfold erf
  have hi : IntegrableOn (fun t : ℝ => exp (-(t ^ 2))) (Ioi 0) := by
    simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hh := h.const_mul (2 / sqrt π)
  have he : (∫ t in Ioi (0 : ℝ), exp (-(t ^ 2))) = sqrt π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [he] at hh
  have hnorm : 2 / sqrt π * (sqrt π / 2) = 1 := by
    field_simp [(sqrt_pos.mpr pi_pos).ne']
  simpa only [hnorm, id_eq] using hh
lemma approx_eq (a y : ℝ) :
    approximation a y =
      factor a y * (sqrt (π / 2) * (1 + erf (sqrt (radius a y / 2) * saddle a y))) := by
  unfold approximation factor
  dsimp
  have h : π / (2 * radius a y) = (π / 2) / radius a y := by ring
  rw [h, sqrt_div (by positivity)]
  ring
lemma approx_reduced_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y => sqrt (π / 2) * (1 + erf (sqrt (radius a y / 2) * saddle a y)))
      atTop (𝓝 (sqrt (π / (1 / 2)))) := by
  have h₁ := tendsto_sqrt_atTop.comp ((radius_tendsto a).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h₂ : Tendsto (fun y => sqrt (radius a y / 2) * saddle a y) atTop atTop :=
    h₁.atTop_mul_atTop₀ (saddle_tendsto ha)
  have h₃ := ((tendsto_const_nhds (x := (1 : ℝ))).add (erf_tendsto.comp h₂)).const_mul (sqrt (π / 2))
  have he : sqrt (π / 2) * (1 + 1) = sqrt (π / (1 / 2)) := by
    rw [show π / (1 / 2) = (π / 2) * (2 ^ 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
    ring
  rw [← he]
  exact h₃
lemma ratio_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y => besselK a y / approximation a y) atTop (𝓝 1) := by
  let c := sqrt (π / (1 / 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have h := (kernel_integral_limit ha).div (approx_reduced_tendsto ha) hc.ne'
  have h' : Tendsto (fun y => (∫ u, kernel a y u) /
      (sqrt (π / 2) * (1 + erf (sqrt (radius a y / 2) * saddle a y)))) atTop (𝓝 1) := by
    have he : sqrt (π / (1 / 2)) / sqrt (π / (1 / 2)) = 1 := div_self hc.ne'
    simpa only [he, Pi.div_def] using h
  refine h'.congr ?_
  intro y
  rw [bessel_eq ha, approx_eq a]
  have hne : factor a y ≠ 0 := by
    unfold factor
    exact div_ne_zero (exp_ne_zero _) (mul_ne_zero two_ne_zero (sqrt_pos.mpr (radius_pos ha y)).ne')
  rw [mul_div_mul_left _ _ hne]
end BesselAux

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_315197.main := by
  intro a ha
  exact (BesselAux.ratio_tendsto ha).comp
    (tendsto_atTop_add_const_right _ (-(1 / 2 : ℝ)) tendsto_natCast_atTop_atTop)

