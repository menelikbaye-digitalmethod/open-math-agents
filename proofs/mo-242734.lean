import OMAStatements.S_mo_242734

/-!
Proof for MathOverflow 242734, with no residues.

For `0 < s < 1` the Stieltjes-type integral `J_s(w) = ∫_0^∞ x^(s-1) / (x + w) dx` equals
`w^(s-1) π / sin(π s)`. For real `w > 0` this follows by scaling and the substitution
`t = u / (1 - u)`, which turns it into the Beta integral `B(s, 1 - s) = Γ(s) Γ(1 - s)`
(`Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.Gamma_mul_Gamma_one_sub`). For `w` in the
slit plane it follows by the identity theorem, using holomorphy in `w` from differentiation under
the integral sign. For `-1 < α < 0` and `θ = π β ≠ 0`, writing
`1 / (1 + 2 x cos θ + x^2) = Im(1 / (x + e^{-iθ})) / sin θ` gives
`f(α, β) = Im J_{α+1}(e^{-iθ}) / sin θ = π sin(π α β) / (sin(π α) sin(π β))`. The substitution
`x ↦ 1/x` gives `f(α, β) = f(-α, β)`. The derivative of `J_s` at `w = 1` gives
`f(α, 0) = π α / sin(π α)`, and an `arctan` antiderivative gives `f(0, β) = π β / sin(π β)`.
Symmetry follows on the whole square.
-/

open OMA.S_mo_242734

namespace OMA.P_mo_242734

open Real MeasureTheory Set

lemma integrableOn_rpow_div_one_add {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun x : ℝ => x ^ (s - 1) / (1 + x)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ (s - 1) / (1 + x)) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    exact ((continuousAt_id.rpow_const (Or.inl hx'.ne')).div (continuousAt_const.add continuousAt_id)
      (by change (1 : ℝ) + x ≠ 0; linarith)).continuousWithinAt
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h1.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hx0.le _) (by linarith))]
    exact div_le_self (rpow_nonneg hx0.le _) (by linarith)
  · have h1 : IntegrableOn (fun x : ℝ => x ^ (s - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h1.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hx0.le _) (by linarith))]
    have : x ^ (s - 2) = x ^ (s - 1) / x := by
      rw [show s - 2 = (s - 1) - 1 by ring, rpow_sub_one hx0.ne']
    rw [this]
    exact div_le_div_of_nonneg_left (rpow_nonneg hx0.le _) hx0 (by linarith)

lemma integral_beta_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (-s) = π / Real.sin (π * s) := by
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s : ℂ)) (t := 1 - (s : ℂ))
    (by simpa using hs0) (by simp; linarith)
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at hG
  have hB : Complex.betaIntegral (s : ℂ) (1 - s) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu0, Complex.ofReal_cpow hu1]
    push_cast
    congr 2
    ring
  rw [hB] at hG
  have : ((π / Real.sin (π * s) : ℝ) : ℂ) = (π : ℂ) / Complex.sin (π * s) := by push_cast; rfl
  exact_mod_cast hG.symm.trans this.symm

lemma integral_rpow_div_one_add {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) = π / Real.sin (π * s) := by
  set φ : ℝ → ℝ := fun u => u / (1 - u) with hφ
  have himg : φ '' Ioo 0 1 = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioo, mem_Ioi, hφ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (by linarith)
    · intro hx
      refine ⟨x / (1 + x), ⟨div_pos hx (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
      field_simp
      ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (1 / (1 - u) ^ 2) (Ioo 0 1) u := by
    intro u hu
    have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have := (hasDerivAt_id' u).div ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)) h1
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hinj : InjOn φ (Ioo 0 1) := by
    intro a ha b hb hab
    simp only [hφ] at hab
    have h1 : (1 : ℝ) - a ≠ 0 := by linarith [ha.2]
    have h2 : (1 : ℝ) - b ≠ 0 := by linarith [hb.2]
    field_simp at hab
    linarith
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun x : ℝ => x ^ (s - 1) / (1 + x))
  rw [himg] at key
  rw [key, ← integral_beta_Ioo hs0 hs1]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  simp only [hφ, smul_eq_mul]
  rw [abs_of_pos (by positivity), div_rpow hu0.le hu1.le, rpow_neg hu1.le]
  have e1 : (1 - u) ^ s = (1 - u) ^ (s - 1) * (1 - u) := by
    rw [← rpow_add_one hu1.ne']; ring_nf
  have e2 : 1 + u / (1 - u) = 1 / (1 - u) := by field_simp; ring
  rw [e2, e1]
  have : (0 : ℝ) < (1 - u) ^ (s - 1) := rpow_pos_of_pos hu1 _
  field_simp


lemma integral_rpow_div_add {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 0 < w) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + w) = w ^ (s - 1) * (π / Real.sin (π * s)) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ (s - 1) / (x + w)) 0 hw
  rw [mul_zero] at h
  have h2 : ∫ x in Ioi (0 : ℝ), (w * x) ^ (s - 1) / (w * x + w) =
      w ^ (s - 1) / w * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    rw [mul_rpow hw.le hx0.le]
    field_simp
    ring
  rw [h2, integral_rpow_div_one_add hs0 hs1, smul_eq_mul] at h
  field_simp at h
  rw [← h, mul_comm s π]
  ring

open Complex in
/-- The complex Stieltjes-type integral `J_s(w) = ∫_0^∞ x^(s-1) / (x + w) dx`. -/
noncomputable def J (s : ℝ) (w : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w)

open Complex in
lemma J_ofReal {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 0 < w) :
    J s w = ((w ^ (s - 1) * (π / Real.sin (π * s)) : ℝ) : ℂ) := by
  rw [← integral_rpow_div_add hs0 hs1 hw, ← integral_complex_ofReal, J]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  push_cast; rfl

open Complex in
lemma norm_add_ge {w0 : ℂ} {x : ℝ} (hx : 0 ≤ x) : max w0.re |w0.im| ≤ ‖(x : ℂ) + w0‖ := by
  apply max_le
  · have := Complex.re_le_norm ((x : ℂ) + w0)
    simp at this; linarith
  · have := Complex.abs_im_le_norm ((x : ℂ) + w0)
    simpa using this

open Complex in
lemma lower_bound {w0 w : ℂ} (ha : 0 < max w0.re |w0.im|)
    (hw : ‖w - w0‖ ≤ max w0.re |w0.im| / 2) {x : ℝ} (hx : 0 ≤ x) :
    min (1 / 2) (max w0.re |w0.im| / (4 * (‖w0‖ + max w0.re |w0.im| / 2) + 4)) * (1 + x) ≤
      ‖(x : ℂ) + w‖ := by
  set a := max w0.re |w0.im|
  set R := ‖w0‖ + a / 2 with hRdef
  have hR : 0 ≤ R := by positivity
  have h1 : a / 2 ≤ ‖(x : ℂ) + w‖ := by
    have := norm_add_ge (w0 := w0) hx
    have h2 : ‖(x : ℂ) + w0‖ ≤ ‖(x : ℂ) + w‖ + ‖w - w0‖ := by
      calc ‖(x : ℂ) + w0‖ = ‖((x : ℂ) + w) - (w - w0)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have h3 : x - R ≤ ‖(x : ℂ) + w‖ := by
    have h4 : ‖w‖ ≤ R := by
      calc ‖w‖ = ‖w0 + (w - w0)‖ := by ring_nf
        _ ≤ ‖w0‖ + ‖w - w0‖ := norm_add_le _ _
        _ ≤ R := by rw [hRdef]; linarith
    have h5 : ‖(x : ℂ)‖ ≤ ‖(x : ℂ) + w‖ + ‖w‖ := by
      calc ‖(x : ℂ)‖ = ‖((x : ℂ) + w) - w‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at h5
    linarith
  rcases le_total x (2 * R + 1) with hxR | hxR
  · calc min (1 / 2) (a / (4 * R + 4)) * (1 + x) ≤ a / (4 * R + 4) * (2 * R + 2) := by
          apply mul_le_mul (min_le_right _ _) (by linarith) (by linarith) (by positivity)
      _ = a / 2 := by field_simp; ring
      _ ≤ _ := h1
  · calc min (1 / 2) (a / (4 * R + 4)) * (1 + x) ≤ 1 / 2 * (1 + x) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ ≤ x - R := by linarith
      _ ≤ _ := h3

open Complex in
lemma J_hasDerivAt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {w0 : ℂ} (hw0 : w0 ∈ slitPlane) :
    HasDerivAt (J s) (∫ x in Ioi (0 : ℝ), -((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w0) ^ 2) w0 := by
  set a := max w0.re |w0.im| with ha_def
  have ha : 0 < a := by
    rcases mem_slitPlane_iff.1 hw0 with h | h
    · exact lt_max_of_lt_left h
    · exact lt_max_of_lt_right (abs_pos.2 h)
  set c := min (1 / 2) (a / (4 * (‖w0‖ + a / 2) + 4)) with hc_def
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hint := integrableOn_rpow_div_one_add hs0 hs1
  have hlb : ∀ w ∈ Metric.closedBall w0 (a / 2), ∀ x : ℝ, 0 < x →
      c * (1 + x) ≤ ‖(x : ℂ) + w‖ := by
    intro w hw x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact lower_bound ha hw hx.le
  have hne : ∀ w ∈ Metric.closedBall w0 (a / 2), ∀ x : ℝ, 0 < x → (x : ℂ) + w ≠ 0 := by
    intro w hw x hx h
    have := hlb w hw x hx
    rw [h, norm_zero] at this
    nlinarith
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable
      (fun x : ℝ => ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w)) (volume.restrict (Ioi 0)) :=
    fun w => (by fun_prop : Measurable fun x : ℝ => ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w)).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w x => ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w))
    (F' := fun w x => -((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w) ^ 2)
    (bound := fun x => x ^ (s - 1) / (1 + x) / c ^ 2)
    (Metric.closedBall_mem_nhds w0 (by positivity : 0 < a / 2))
    (Filter.Eventually.of_forall hmeas)
    (by
      refine (hint.div_const c).mono' (hmeas w0) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
      have hx0 : 0 < x := hx
      have hl := hlb w0 (Metric.mem_closedBall_self (by positivity)) x hx0
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx0.le _),
        div_div]
      exact div_le_div_of_nonneg_left (rpow_nonneg hx0.le _) (mul_pos (by linarith) hc)
        (by linarith))
    (by fun_prop : Measurable fun x : ℝ => -((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w0) ^ 2).aestronglyMeasurable
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx w hw => ?_)
      have hx0 : 0 < x := hx
      have hl := hlb w hw x hx0
      have hcx : 0 < c * (1 + x) := mul_pos hc (by linarith)
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg hx0.le _), div_le_iff₀ (pow_pos (lt_of_lt_of_le hcx hl) 2)]
      have hp := rpow_nonneg hx0.le (s - 1)
      have h1 : (c * (1 + x)) ^ 2 ≤ ‖(x : ℂ) + w‖ ^ 2 := pow_le_pow_left₀ hcx.le hl 2
      have h2 : x ^ (s - 1) / (1 + x) / c ^ 2 * (c * (1 + x)) ^ 2 = x ^ (s - 1) * (1 + x) := by
        field_simp
      have h3 : x ^ (s - 1) ≤ x ^ (s - 1) * (1 + x) := le_mul_of_one_le_right hp (by linarith)
      calc x ^ (s - 1) ≤ x ^ (s - 1) / (1 + x) / c ^ 2 * (c * (1 + x)) ^ 2 := by rw [h2]; exact h3
        _ ≤ x ^ (s - 1) / (1 + x) / c ^ 2 * ‖(x : ℂ) + w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (div_nonneg hp (by linarith)) (pow_nonneg hc.le 2)))
    (hint.div_const _)
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx w hw => ?_)
      have hx0 : 0 < x := hx
      have hn := hne w hw x hx0
      have := (hasDerivAt_const w (((x ^ (s - 1) : ℝ) : ℂ))).div
        ((hasDerivAt_id w).const_add (x : ℂ)) hn
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
      ring)
  exact h.2


open Complex in
lemma J_integrable {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {w0 : ℂ} (hw0 : w0 ∈ slitPlane) :
    IntegrableOn (fun x : ℝ => ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w0)) (Ioi 0) := by
  set a := max w0.re |w0.im| with ha_def
  have ha : 0 < a := by
    rcases mem_slitPlane_iff.1 hw0 with h | h
    · exact lt_max_of_lt_left h
    · exact lt_max_of_lt_right (abs_pos.2 h)
  set c := min (1 / 2) (a / (4 * (‖w0‖ + a / 2) + 4)) with hc_def
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ((integrableOn_rpow_div_one_add hs0 hs1).div_const c).mono'
    (by fun_prop : Measurable fun x : ℝ => ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w0)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
  have hx0 : 0 < x := hx
  have hl := lower_bound ha (w := w0) (by simp; positivity) hx0.le
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx0.le _), div_div]
  exact div_le_div_of_nonneg_left (rpow_nonneg hx0.le _) (mul_pos (by linarith) hc) (by linarith)

open Complex Filter Topology in
lemma J_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {w : ℂ} (hw : w ∈ slitPlane) :
    J s w = w ^ ((s - 1 : ℝ) : ℂ) * ((π / Real.sin (π * s) : ℝ) : ℂ) := by
  have hJ : AnalyticOnNhd ℂ (J s) slitPlane := by
    have : DifferentiableOn ℂ (J s) slitPlane := fun w hw =>
      (J_hasDerivAt hs0 hs1 hw).differentiableAt.differentiableWithinAt
    exact this.analyticOnNhd isOpen_slitPlane
  have hG : AnalyticOnNhd ℂ (fun w : ℂ => w ^ ((s - 1 : ℝ) : ℂ) * ((π / Real.sin (π * s) : ℝ) : ℂ))
      slitPlane := by
    have : DifferentiableOn ℂ (fun w : ℂ => w ^ ((s - 1 : ℝ) : ℂ) *
        ((π / Real.sin (π * s) : ℝ) : ℂ)) slitPlane := fun w hw =>
      ((differentiableAt_id.cpow_const hw).mul_const _).differentiableWithinAt
    exact this.analyticOnNhd isOpen_slitPlane
  refine hJ.eqOn_of_preconnected_of_frequently_eq hG (StarConvex.isPathConnected Complex.starConvex_one_slitPlane one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane ?_ hw
  have hu : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
      have h2 := (continuous_ofReal.tendsto 1).comp h1
      rw [ofReal_one] at h2
      exact h2
    · refine Eventually.of_forall fun n => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_one]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine hu.frequently (Eventually.of_forall fun n => ?_).frequently
  have hv : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
  rw [J_ofReal hs0 hs1 hv, ← ofReal_cpow hv.le, ← ofReal_mul]

open Complex Filter Topology in
lemma integral_rpow_div_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + 1) ^ 2 = (1 - s) * (π / Real.sin (π * s)) := by
  have hJd := J_hasDerivAt hs0 hs1 one_mem_slitPlane
  set K : ℂ := ((π / Real.sin (π * s) : ℝ) : ℂ)
  have hGd : HasDerivAt (fun w : ℂ => w ^ ((s - 1 : ℝ) : ℂ) * K)
      (((s - 1 : ℝ) : ℂ) * 1 ^ (((s - 1 : ℝ) : ℂ) - 1) * 1 * K) 1 :=
    ((hasDerivAt_id (1 : ℂ)).cpow_const one_mem_slitPlane).mul_const K
  have hev : (fun w : ℂ => w ^ ((s - 1 : ℝ) : ℂ) * K) =ᶠ[𝓝 1] J s := by
    filter_upwards [isOpen_slitPlane.mem_nhds one_mem_slitPlane] with w hw
    exact (J_eq hs0 hs1 hw).symm
  have huniq := hJd.unique (hGd.congr_of_eventuallyEq hev.symm)
  rw [one_cpow, mul_one, mul_one] at huniq
  have hint : (∫ x in Ioi (0 : ℝ), -((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + 1) ^ 2) =
      -(((∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + 1) ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    push_cast; ring
  rw [hint] at huniq
  have : (((∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + 1) ^ 2) : ℝ) : ℂ) =
      (((1 - s) * (π / Real.sin (π * s)) : ℝ) : ℂ) := by
    rw [show (((1 - s) * (π / Real.sin (π * s)) : ℝ) : ℂ) = -(((s - 1 : ℝ) : ℂ) * K) by
      simp only [K]; push_cast; ring]
    rw [← huniq, neg_neg]
  exact_mod_cast this


lemma cos_gt_neg_one {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) : -1 < Real.cos (π * β) := by
  have h1 : |π * β| < π := by
    rw [abs_mul, abs_of_pos pi_pos]
    have := abs_lt.2 ⟨hβ.1, hβ.2⟩
    nlinarith [pi_pos]
  rw [← Real.cos_abs]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl h1
  rwa [Real.cos_pi] at this

lemma den_ge {β x : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) (hx : 0 ≤ x) :
    min 1 (1 + Real.cos (π * β)) * (1 + x ^ 2) ≤ 1 + 2 * x * Real.cos (π * β) + x ^ 2 := by
  have hc := cos_gt_neg_one hβ
  rcases le_total 0 (Real.cos (π * β)) with h | h
  · calc min 1 (1 + Real.cos (π * β)) * (1 + x ^ 2) ≤ 1 * (1 + x ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ _ := by nlinarith
  · calc min 1 (1 + Real.cos (π * β)) * (1 + x ^ 2) ≤ (1 + Real.cos (π * β)) * (1 + x ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (x - 1)]

lemma den_pos {β x : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) (hx : 0 ≤ x) :
    0 < 1 + 2 * x * Real.cos (π * β) + x ^ 2 := by
  have hc := cos_gt_neg_one hβ
  have hk : 0 < min 1 (1 + Real.cos (π * β)) := lt_min one_pos (by linarith)
  exact lt_of_lt_of_le (by positivity) (den_ge hβ hx)

lemma integrableOn_rpow_div_one_add_sq {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (fun x : ℝ => x ^ α / (1 + x ^ 2)) (Ioi 0) := by
  have hmeas : Measurable (fun x : ℝ => x ^ α / (1 + x ^ 2)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun x : ℝ => x ^ α) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hα.1)
    refine h1.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hx0.le _) (by positivity))]
    exact div_le_self (rpow_nonneg hx0.le _) (by nlinarith)
  · have h1 : IntegrableOn (fun x : ℝ => x ^ (α - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [hα.2]) one_pos
    refine h1.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hx0.le _) (by positivity))]
    have : x ^ (α - 2) = x ^ α / x ^ 2 := by
      rw [rpow_sub hx0, rpow_two]
    rw [this]
    exact div_le_div_of_nonneg_left (rpow_nonneg hx0.le _) (by positivity) (by linarith)

lemma integrand_integrable {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (hβ : β ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (integrand α β) (Ioi 0) := by
  have hc := cos_gt_neg_one hβ
  set k := min 1 (1 + Real.cos (π * β)) with hk_def
  have hk : 0 < k := lt_min one_pos (by linarith)
  refine ((integrableOn_rpow_div_one_add_sq hα).div_const k).mono'
    (by unfold integrand; fun_prop : Measurable (integrand α β)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
  have hx0 : 0 < x := hx
  have hd := den_ge hβ hx0.le
  have hdp := den_pos hβ hx0.le
  unfold integrand
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (rpow_nonneg hx0.le _) hdp.le), div_div]
  exact div_le_div_of_nonneg_left (rpow_nonneg hx0.le _) (by positivity) (by linarith)

lemma f_neg {α β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) : f α β = f (-α) β := by
  have h := integral_comp_rpow_Ioi (integrand α β) (p := -1) (by norm_num)
  unfold f
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  have hdp := den_pos hβ hx0.le
  simp only [integrand, smul_eq_mul]
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, rpow_neg_one, Real.inv_rpow hx0.le, rpow_neg hx0.le,
    rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hxa : 0 < x ^ α := rpow_pos_of_pos hx0 α
  norm_num
  field_simp
  ring


open Complex in
lemma f_closed_neg {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (-1 : ℝ) 1) (hβ0 : β ≠ 0) :
    f α β = π * Real.sin (π * α * β) / (Real.sin (π * α) * Real.sin (π * β)) := by
  set θ := π * β with hθ
  have hθ1 : -π < θ := by rw [hθ]; nlinarith [pi_pos, hβ.1]
  have hθ2 : θ < π := by rw [hθ]; nlinarith [pi_pos, hβ.2]
  have hsin : Real.sin θ ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt hθ1 hθ2, hθ]
    exact mul_ne_zero pi_pos.ne' hβ0
  set w : ℂ := cexp (-((θ : ℂ) * I)) with hw
  have hwre : w.re = Real.cos θ := by
    rw [hw, exp_re]; simp
  have hwim : w.im = -Real.sin θ := by
    rw [hw, exp_im]; simp
  have hwslit : w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by rw [hwim]; exact neg_ne_zero.2 hsin))
  set s := α + 1 with hs
  have hs0 : 0 < s := by linarith [hα.1]
  have hs1 : s < 1 := by linarith [hα.2]
  have hsα : s - 1 = α := by rw [hs]; ring
  have hpt : ∀ x ∈ Ioi (0 : ℝ), integrand α β x =
      (Real.sin θ)⁻¹ * (((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w)).im := by
    intro x hx
    have hx0 : 0 < x := hx
    have hdp := den_pos hβ hx0.le
    have hnorm : normSq ((x : ℂ) + w) = 1 + 2 * x * Real.cos θ + x ^ 2 := by
      rw [normSq_apply]; simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add, hwre, hwim]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [div_im, hnorm]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub, add_im, ofReal_im, zero_add, hwim,
      hsα, integrand]
    rw [← hθ]
    field_simp
  have hint := J_integrable hs0 hs1 hwslit
  unfold f
  have him := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at him
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, him]
  have hJ : (∫ x in Ioi (0 : ℝ), ((x ^ (s - 1) : ℝ) : ℂ) / ((x : ℂ) + w)) = J s w := rfl
  rw [hJ, J_eq hs0 hs1 hwslit, hsα]
  have hlog : log w = -((θ : ℂ) * I) := by
    rw [hw, Complex.log_exp]
    · simp; linarith
    · simp; linarith
  have hpow : w ^ ((α : ℝ) : ℂ) = cexp (((-θ * α : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero (by rw [hw]; exact exp_ne_zero _), hlog]
    congr 1; push_cast; ring
  rw [hpow, mul_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, ofReal_re, ofReal_im, mul_zero,
    zero_add]
  have hsinpi : Real.sin (π * s) = -Real.sin (π * α) := by
    rw [hs, show π * (α + 1) = π * α + π by ring, Real.sin_add_pi]
  rw [hsinpi, show -θ * α = -(π * α * β) by rw [hθ]; ring, Real.sin_neg]
  have hsa : Real.sin (π * α) ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [pi_pos, hα.1]) (by nlinarith [pi_pos, hα.2])]
    exact mul_ne_zero pi_pos.ne' (by linarith [hα.2])
  field_simp

/-- The value `π t / sin(π t)` of `f(t, 0) = f(0, t)`. -/
noncomputable def g (t : ℝ) : ℝ := π * t / Real.sin (π * t)

lemma g_neg (t : ℝ) : g (-t) = g t := by
  unfold g; rw [show π * -t = -(π * t) by ring, Real.sin_neg]; ring

lemma f_alpha_zero_neg {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) : f α 0 = g α := by
  have h := integral_rpow_div_sq (s := α + 1) (by linarith [hα.1]) (by linarith [hα.2])
  unfold f g
  rw [show α + 1 - 1 = α by ring] at h
  have hpt : ∀ x ∈ Ioi (0 : ℝ), integrand α 0 x = x ^ α / (x + 1) ^ 2 := by
    intro x _
    simp only [integrand, mul_zero, Real.cos_zero]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, h,
    show π * (α + 1) = π * α + π by ring, Real.sin_add_pi]
  have hsa : Real.sin (π * α) ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [pi_pos, hα.1]) (by nlinarith [pi_pos, hα.2])]
    exact mul_ne_zero pi_pos.ne' (by linarith [hα.2])
  field_simp
  ring

lemma f_alpha_zero {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (hα0 : α ≠ 0) : f α 0 = g α := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne hα0 with h | h
  · exact f_alpha_zero_neg ⟨hα.1, h⟩
  · rw [f_neg h0, f_alpha_zero_neg ⟨by linarith [hα.2], by linarith⟩, g_neg]

lemma f_zero_beta_pos {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) : f 0 β = g β := by
  set θ := π * β with hθ
  have hθ0 : 0 < θ := mul_pos pi_pos hβ.1
  have hθπ : θ < π := by rw [hθ]; nlinarith [pi_pos, hβ.2]
  set σ := Real.sin θ
  set c := Real.cos θ
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hβ' : β ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  have hpyth : σ ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  set F : ℝ → ℝ := fun x => Real.arctan ((x + c) / σ) / σ with hF
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (integrand 0 β x) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hdp := den_pos hβ' hx0.le
    have h1 : HasDerivAt (fun x : ℝ => (x + c) / σ) (1 / σ) x :=
      ((hasDerivAt_id x).add_const c).div_const σ
    have h2 := (h1.arctan).div_const σ
    have hden : σ ^ 2 + (x + c) ^ 2 = 1 + 2 * x * c + x ^ 2 := by nlinarith [hpyth]
    refine h2.congr_deriv ?_
    simp only [integrand, rpow_zero]
    rw [← hθ]
    calc 1 / (1 + ((x + c) / σ) ^ 2) * (1 / σ) / σ = 1 / (σ ^ 2 + (x + c) ^ 2) := by
          field_simp
      _ = 1 / (1 + 2 * x * c + x ^ 2) := by rw [hden]
  have hlim : Filter.Tendsto F Filter.atTop (nhds ((π / 2) / σ)) := by
    have h1 : Filter.Tendsto (fun x : ℝ => (x + c) / σ) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id).atTop_div_const hσ
    have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    exact h2.div_const σ
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    ((Real.continuous_arctan.comp ((continuous_id.add continuous_const).div_const σ)).div_const
      σ).continuousWithinAt
  have hint := integrand_integrable (α := 0) ⟨by norm_num, by norm_num⟩ hβ'
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  unfold f g
  rw [key]
  simp only [hF, zero_add]
  have hcot : c / σ = Real.tan (π / 2 - θ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [hcot, Real.arctan_tan (by linarith) (by linarith), ← hθ, show Real.sin θ = σ from rfl]
  field_simp
  ring

lemma f_zero_beta {β : ℝ} (hβ : β ∈ Ioo (-1 : ℝ) 1) (hβ0 : β ≠ 0) : f 0 β = g β := by
  rcases lt_or_gt_of_ne hβ0 with h | h
  · have hsym : f 0 β = f 0 (-β) := by
      unfold f integrand
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [show π * -β = -(π * β) by ring, Real.cos_neg]
    rw [hsym, f_zero_beta_pos ⟨by linarith, by linarith [hβ.1]⟩, g_neg]
  · exact f_zero_beta_pos ⟨h, hβ.2⟩


lemma f_closed {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) (hβ : β ∈ Ioo (-1 : ℝ) 1) (hα0 : α ≠ 0)
    (hβ0 : β ≠ 0) :
    f α β = π * Real.sin (π * α * β) / (Real.sin (π * α) * Real.sin (π * β)) := by
  rcases lt_or_gt_of_ne hα0 with h | h
  · exact f_closed_neg ⟨hα.1, h⟩ hβ hβ0
  · rw [f_neg hβ, f_closed_neg ⟨by linarith [hα.2], by linarith⟩ hβ hβ0,
      show π * -α * β = -(π * α * β) by ring, show π * -α = -(π * α) by ring, Real.sin_neg,
      Real.sin_neg]
    ring

end OMA.P_mo_242734

open OMA.P_mo_242734 in
theorem OMA.solution : type_of% @OMA.S_mo_242734.main := by
  refine ⟨fun α β hα hβ => integrand_integrable hα hβ, fun α β hα hβ hα0 hβ0 => f_closed hα hβ hα0 hβ0,
    fun α β hα hβ => ?_⟩
  by_cases hα0 : α = 0
  · by_cases hβ0 : β = 0
    · rw [hα0, hβ0]
    · rw [hα0, f_zero_beta hβ hβ0, f_alpha_zero hβ hβ0]
  · by_cases hβ0 : β = 0
    · rw [hβ0, f_zero_beta hα hα0, f_alpha_zero hα hα0]
    · rw [f_closed hα hβ hα0 hβ0, f_closed hβ hα hβ0 hα0]
      ring_nf
