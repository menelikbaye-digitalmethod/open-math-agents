import OMAStatements.S_mo_293239

/-!
Proof sketch. The breakpoint set `S` is countable, so a.e. `t` lies off `S`, where `f` is
differentiable. Fix such a `t`. By Fubini,
`∫_0^R Im(f̂(ξ) e^{2πiξt}) dξ = ∫ f(t-u) (1 - cos 2πRu)/(2πu) du`.
Write `f(t-u) = u φ(u) + f(t) 1_{(-1,1]}(u)` with `φ` integrable (differentiability at `t`
bounds `φ` near `0`). The `f(t)` part integrates to `0` by oddness, and the rest is
`(1/2π)(∫ φ - ∫ φ(u) cos(2πRu) du)`, which tends to `(1/2π) ∫ φ` by Riemann-Lebesgue.
-/

open MeasureTheory Filter Topology FourierTransform Real

namespace OMA.S_mo_293239

theorem im_eq (f : ℝ → ℝ) (hf : Integrable f) (t ξ : ℝ) :
    (𝓕 (fun x => (f x : ℂ)) ξ * Complex.exp (2 * π * ξ * t * Complex.I)).im
      = ∫ u, f (t - u) * Real.sin (2 * π * ξ * u) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • (f v : ℂ)
      * Complex.exp (2 * π * ξ * t * Complex.I)
        = (f v : ℂ) * Complex.exp (↑(2 * π * ξ * (t - v)) * Complex.I) := by
    intro v
    rw [smul_eq_mul, mul_comm (Complex.exp _) (f v : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hpt]
  have hint : Integrable (fun v : ℝ => (f v : ℂ) * Complex.exp (↑(2 * π * ξ * (t - v)) * Complex.I)) := by
    refine Integrable.mono' hf.abs ?_ ?_
    · exact hf.ofReal.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(2 * π * ξ * (t - v)) * Complex.I)).aestronglyMeasurable
    · refine Eventually.of_forall fun v => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one, Real.norm_eq_abs]
  have h1 := integral_im hint
  simp only [RCLike.im_to_complex] at h1
  rw [← h1]
  simp_rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [← integral_sub_left_eq_self _ (μ := volume) t]
  simp only [sub_sub_cancel]

theorem inner_sin (R u : ℝ) :
    ∫ ξ in (0 : ℝ)..R, Real.sin (2 * π * ξ * u) = (1 - Real.cos (2 * π * R * u)) / (2 * π * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hc : (2 * π * u) ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := R) Real.sin hc
  have e : ∀ ξ, 2 * π * ξ * u = 2 * π * u * ξ := fun ξ => by ring
  simp_rw [e, h, integral_sin, mul_zero, Real.cos_zero, smul_eq_mul]
  rw [show 2 * π * u * R = 2 * π * R * u by ring]
  field_simp

theorem fubini (f : ℝ → ℝ) (hf : Integrable f) (t R : ℝ) (hR : 0 ≤ R) :
    ∫ ξ in (0 : ℝ)..R, ∫ u, f (t - u) * Real.sin (2 * π * ξ * u)
      = ∫ u, f (t - u) * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u)) := by
  have hft : Integrable (fun u => f (t - u)) := hf.comp_sub_left t
  rw [intervalIntegral.integral_of_le hR]
  have hint : Integrable (Function.uncurry fun ξ u => f (t - u) * Real.sin (2 * π * ξ * u))
      ((volume.restrict (Set.Ioc 0 R)).prod volume) := by
    have hb : Integrable (fun z : ℝ × ℝ => (1 : ℝ) * |f (t - z.2)|)
        ((volume.restrict (Set.Ioc 0 R)).prod volume) := by
      exact Integrable.mul_prod (μ := volume.restrict (Set.Ioc (0:ℝ) R)) (ν := volume)
        (f := fun _ : ℝ => (1 : ℝ)) (integrable_const _) hft.abs
    refine hb.mono' ?_ ?_
    · exact hft.aestronglyMeasurable.comp_snd.mul
        (by fun_prop : Continuous fun z : ℝ × ℝ => Real.sin (2 * π * z.1 * z.2)).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      simp only [Function.uncurry, one_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [integral_integral_swap hint]
  congr 1
  ext u
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul, inner_sin]

theorem odd_zero (c R : ℝ) :
    ∫ u in (-1 : ℝ)..1, c * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun u => c * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u)))
  simp only [neg_neg] at h
  have e : ∀ u : ℝ, c * ((1 - Real.cos (2 * π * R * -u)) / (2 * π * -u))
      = -(c * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u))) := by
    intro u
    rw [mul_neg, Real.cos_neg, mul_neg, div_neg, mul_neg]
  simp_rw [e, intervalIntegral.integral_neg] at h
  linarith

theorem kernel_bound (R u : ℝ) (hu : |u| ≤ 1) :
    |(1 - Real.cos (2 * π * R * u)) / (2 * π * u)| ≤ π * R ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp; positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * π * R * u)
  have h2 := Real.cos_le_one (2 * π * R * u)
  have hpu : 0 < |2 * π * u| := by positivity
  rw [abs_div, div_le_iff₀ hpu, abs_of_nonneg (by linarith)]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2), abs_of_pos Real.pi_pos]
  have hau : |u| ^ 2 ≤ |u| := by nlinarith [abs_nonneg u]
  have : (2 * π * R * u) ^ 2 / 2 = 2 * π ^ 2 * R ^ 2 * |u| ^ 2 := by
    rw [sq_abs]; ring
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hau (by positivity : 0 ≤ 2 * π ^ 2 * R ^ 2)]

theorem key (f : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |f x| ≤ M) (hf : Integrable f) (t : ℝ)
    (hd : DifferentiableAt ℝ f t) : ∃ L : ℝ, Tendsto (fun R : ℝ => ∫ ξ in (0 : ℝ)..R,
      (𝓕 (fun x => (f x : ℂ)) ξ * Complex.exp (2 * Real.pi * ξ * t * Complex.I)).im)
      atTop (𝓝 L) := by
  have hft : Integrable (fun u => f (t - u)) := hf.comp_sub_left t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- local Lipschitz bound at t
  obtain ⟨K, hK⟩ := hd.isBigO_sub.bound
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.mp hK
  set I : Set ℝ := Set.Ioc (-1) 1 with hI
  let φ : ℝ → ℝ := fun u => (f (t - u) - I.indicator (fun _ => f t) u) / u
  have hφb : ∀ u, |φ u| ≤ |f (t - u)| + I.indicator (fun _ => |K| + 2 * M / δ) u := by
    intro u
    by_cases huI : u ∈ I
    · rw [Set.indicator_of_mem huI]
      simp only [φ, Set.indicator_of_mem huI]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp; positivity
      rw [abs_div]
      have hpu : 0 < |u| := abs_pos.mpr hu0
      rw [div_le_iff₀ hpu]
      by_cases hsmall : |u| < δ
      · have := hδK (y := t - u) (by simpa [Real.dist_eq, abs_sub_comm] using hsmall)
        simp only [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] at this
        nlinarith [abs_nonneg K, le_abs_self K, abs_nonneg (f (t - u)), div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM0) hδ.le]
      · push_neg at hsmall
        have h1 : |f (t - u) - f t| ≤ 2 * M := by
          have := abs_sub (f (t - u)) (f t); linarith [hM (t - u), hM t]
        have h2 : 2 * M ≤ (2 * M / δ) * |u| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
        nlinarith [abs_nonneg K, abs_nonneg (f (t - u)), div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM0) hδ.le]
    · rw [Set.indicator_of_notMem huI, add_zero]
      simp only [φ, Set.indicator_of_notMem huI, sub_zero]
      have hu1 : 1 ≤ |u| := by
        simp only [hI, Set.mem_Ioc, not_and_or, not_lt, not_le] at huI
        rcases huI with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [abs_div]
      exact div_le_self (abs_nonneg _) hu1
  have hφm : AEStronglyMeasurable φ := by
    refine AEMeasurable.aestronglyMeasurable ?_
    refine AEMeasurable.div ?_ aemeasurable_id
    exact hft.aemeasurable.sub
      ((measurable_const.indicator measurableSet_Ioc).aemeasurable)
  have hφ : Integrable φ := by
    have hc : Integrable (I.indicator (fun _ : ℝ => |K| + 2 * M / δ)) := by
      have : IntegrableOn (fun _ : ℝ => |K| + 2 * M / δ) I :=
        (continuous_const.integrableOn_Icc (a := -1) (b := 1)).mono_set Set.Ioc_subset_Icc_self
      exact this.integrable_indicator measurableSet_Ioc
    refine Integrable.mono' (hft.abs.add hc) hφm (Eventually.of_forall fun u => ?_)
    simpa [Real.norm_eq_abs] using hφb u
  -- Riemann-Lebesgue
  have hRL : Tendsto (fun R : ℝ => ∫ u, φ u * Real.cos (2 * π * R * u)) atTop (𝓝 0) := by
    have h := (Real.tendsto_integral_exp_smul_cocompact (fun v => (φ v : ℂ))).mono_left
      atTop_le_cocompact
    have h2 := (Complex.continuous_re.tendsto 0).comp h
    simp only [Complex.zero_re] at h2
    refine h2.congr fun w => ?_
    simp only [Function.comp_apply]
    have hint : Integrable (fun v : ℝ => 𝐞 (-(v * w)) • (φ v : ℂ)) := by
      refine Integrable.mono' hφ.abs ?_ (Eventually.of_forall fun v => ?_)
      · simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
        exact (by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (↑(2 * π * -(v * w)) * Complex.I)).aestronglyMeasurable.mul
          hφ.ofReal.aestronglyMeasurable
      · rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h3 := integral_re hint
    simp only [RCLike.re_to_complex] at h3
    rw [← h3]
    congr 1
    ext v
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re, mul_comm]
    congr 1
    rw [show 2 * π * -(v * w) = -(2 * π * w * v) by ring, Real.cos_neg]
  refine ⟨(1 / (2 * π)) * ∫ u, φ u, ?_⟩
  have hlim : Tendsto (fun R : ℝ => (1 / (2 * π)) * (∫ u, φ u)
      - (1 / (2 * π)) * (∫ u, φ u * Real.cos (2 * π * R * u))) atTop
      (𝓝 ((1 / (2 * π)) * ∫ u, φ u)) := by
    have := (tendsto_const_nhds (x := (1 / (2 * π)) * ∫ u, φ u)).sub (hRL.const_mul (1 / (2 * π)))
    simp only [mul_zero, sub_zero] at this
    exact this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  symm
  simp_rw [im_eq f hf t]
  rw [fubini f hf t R hR]
  have hpt : ∀ u, f (t - u) * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u))
      = (1 / (2 * π)) * φ u - (1 / (2 * π)) * (φ u * Real.cos (2 * π * R * u))
        + I.indicator (fun u => f t * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u))) u := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [φ, Set.indicator_apply]
    by_cases huI : u ∈ I
    · simp only [φ, Set.indicator_of_mem huI]
      field_simp
      ring
    · simp only [φ, Set.indicator_of_notMem huI]
      field_simp
      ring
  simp_rw [hpt]
  have hcos : Integrable (fun u => φ u * Real.cos (2 * π * R * u)) := by
    refine Integrable.mono' hφ.abs (hφm.mul
      (by fun_prop : Continuous fun u : ℝ => Real.cos (2 * π * R * u)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hker : IntegrableOn (fun u => f t * ((1 - Real.cos (2 * π * R * u)) / (2 * π * u))) I := by
    refine Measure.integrableOn_of_bounded (M := |f t| * (π * R ^ 2)) (by simp [hI]) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu => ?_)
      have hu1 : |u| ≤ 1 := by
        obtain ⟨h1, h2⟩ := hu
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (kernel_bound R u hu1) (abs_nonneg _)
  have e1 := integral_add (μ := volume)
    (f := fun u => 1 / (2 * π) * φ u - 1 / (2 * π) * (φ u * Real.cos (2 * π * R * u)))
    ((hφ.const_mul _).sub (hcos.const_mul _)) (hker.integrable_indicator measurableSet_Ioc)
  have e2 := integral_sub (μ := volume) (f := fun u => 1 / (2 * π) * φ u)
    (g := fun u => 1 / (2 * π) * (φ u * Real.cos (2 * π * R * u)))
    (hφ.const_mul _) (hcos.const_mul _)
  rw [e1, e2, integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    odd_zero, add_zero]

end OMA.S_mo_293239

theorem OMA.solution : type_of% @OMA.S_mo_293239.main := by
  intro f ⟨M, hM⟩ hf ⟨S, hS, hsm⟩
  have hc : S.Countable := by
    have hsub : S ⊆ ⋃ n : ℕ, S ∩ Set.Icc (-(n : ℝ)) n := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact Set.mem_iUnion.2 ⟨n, hx, by rw [Set.mem_Icc, ← abs_le]; exact hn⟩
    exact (Set.countable_iUnion fun n => (hS _ _).countable).mono hsub
  filter_upwards [hc.ae_notMem volume] with t ht
  have hnhds : Sᶜ ∈ 𝓝 t := by
    have hF := (hS (t - 1) (t + 1)).isClosed
    have h1 : (S ∩ Set.Icc (t - 1) (t + 1))ᶜ ∈ 𝓝 t :=
      hF.isOpen_compl.mem_nhds (fun h => ht h.1)
    have h2 : Set.Ioo (t - 1) (t + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h1, h2] with y hy1 hy2 hyS
    exact hy1 ⟨hyS, Set.Ioo_subset_Icc_self hy2⟩
  have hd : DifferentiableAt ℝ f t :=
    (hsm.contDiffAt hnhds).differentiableAt (by simp)
  exact OMA.S_mo_293239.key f M hM hf t hd
