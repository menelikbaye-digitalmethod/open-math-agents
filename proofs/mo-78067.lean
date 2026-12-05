import OMAStatements.S_mo_78067

open OMA.S_mo_78067
open MeasureTheory Filter Set
open scoped FourierTransform ContDiff Topology Real

private noncomputable def scale (k : ℕ) : ℝ := ((1:ℝ)/2)^k

private noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-x^2)

private noncomputable def f₀ (φ : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ := φ (a*x)*gauss x

private noncomputable def f₁ (φ : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  (a * deriv φ (a*x) - 2*x*φ (a*x))*gauss x

private noncomputable def f₂ (φ : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  (a^2 * deriv (deriv φ) (a*x) - 4*x*(a*deriv φ (a*x)) + (4*x^2-2)*φ (a*x))*gauss x

private noncomputable def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

private theorem scale_le (k : ℕ) : 0 ≤ scale k ∧ scale k ≤ 1 :=
  ⟨by unfold scale; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem trunc_eq (φ : ℝ → ℝ) (k : ℕ) :
    truncGauss φ k = complexify (f₀ φ (scale k)) := by
  funext x
  simp [truncGauss, f₀, gauss, complexify, scale, zpow_neg, zpow_natCast, one_div]

private theorem gauss_deriv (x : ℝ) : HasDerivAt gauss (-2*x*gauss x) x := by
  have hh := (((hasDerivAt_id x).pow 2).neg).exp
  convert hh using 1 <;> first | rfl | (simp [gauss] <;> ring)

private theorem derivs (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a x : ℝ) :
    HasDerivAt (f₀ φ a) (f₁ φ a x) x ∧ HasDerivAt (f₁ φ a) (f₂ φ a x) x := by
  have hψ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  have hc := (hasDerivAt_id x).const_mul a
  have h0 := ((hφ.differentiable (by simp) (a*x)).hasDerivAt).comp x hc
  have h1 := ((hψ.differentiable (by simp) (a*x)).hasDerivAt).comp x hc
  have h2 := ((hasDerivAt_id x).const_mul 2).mul h0
  constructor
  · have hh := h0.mul (gauss_deriv x)
    convert hh using 1 <;> first | rfl | (simp [f₀, f₁] <;> ring)
  · have hh := ((h1.const_mul a).sub h2).mul (gauss_deriv x)
    convert hh using 1 <;> first | rfl | (simp [f₀, f₁, f₂] <;> ring)

private theorem compact_bound (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (by simpa only [Real.norm_eq_abs] using hB x hx : |f x| ≤ B).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_left _ _

private noncomputable def major (B x : ℝ) : ℝ := (10*B)*(1+x^2)*gauss x

private theorem major_int (B : ℝ) : Integrable (major B) := by
  have h₀ : Integrable gauss := by
    unfold gauss
    simpa using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
  have h₂ : Integrable (fun x : ℝ => x^2*gauss x) := by
    simpa [gauss, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := 2) (by norm_num) (by norm_num)
  have hs := (h₀.add h₂).const_mul (10*B)
  convert hs using 1
  funext x
  unfold major
  dsimp
  ring

private theorem all_bounded (φ : ℝ → ℝ) (a B : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hB : 0 ≤ B) (h₀ : ∀ x, |φ x| ≤ B) (h₁ : ∀ x, |deriv φ x| ≤ B)
    (h₂ : ∀ x, |deriv (deriv φ) x| ≤ B) (x : ℝ) :
    |f₀ φ a x| ≤ major B x ∧ |f₁ φ a x| ≤ major B x ∧ |f₂ φ a x| ≤ major B x := by
  have hg : 0 ≤ gauss x := Real.exp_nonneg _
  have hx : |x| ≤ 1+x^2 := by
    have hs := sq_nonneg (|x|-1)
    rw [sub_sq, sq_abs] at hs
    linarith [sq_nonneg x]
  have hzero := h₀ (a*x)
  have hone : |a*deriv φ (a*x)| ≤ B := by
    rw [abs_mul, abs_of_nonneg ha]
    have hb := mul_le_mul ha₁ (h₁ (a*x)) (abs_nonneg _) zero_le_one
    simpa using hb
  have htwo : |a^2*deriv (deriv φ) (a*x)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hb := mul_le_mul (pow_le_one₀ (n := 2) ha ha₁) (h₂ (a*x)) (abs_nonneg _) zero_le_one
    simpa using hb
  have hquad : |4*x^2-2| ≤ 4*x^2+2 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hBx := mul_le_mul_of_nonneg_right hx hB
  have hBsq : 0 ≤ B*x^2 := mul_nonneg hB (sq_nonneg x)
  have hp₀ : |φ (a*x)| ≤ (10*B)*(1+x^2) := by nlinarith only [hzero,hB,hBsq]
  have hp₁ : |a*deriv φ (a*x)-2*x*φ (a*x)| ≤ (10*B)*(1+x^2) := by
    calc
      _ ≤ |a*deriv φ (a*x)| + |2*x*φ (a*x)| := abs_sub _ _
      _ ≤ B + 2*|x| * B := by
        rw [abs_mul (2*x), abs_mul (2:ℝ), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact add_le_add hone (mul_le_mul_of_nonneg_left hzero (by positivity))
      _ ≤ _ := by nlinarith only [hBx,hB,hBsq]
  have hp₂ :
      |a^2*deriv (deriv φ) (a*x)-4*x*(a*deriv φ (a*x))+(4*x^2-2)*φ (a*x)|
        ≤ (10*B)*(1+x^2) := by
    calc
      _ ≤ |a^2*deriv (deriv φ) (a*x)-4*x*(a*deriv φ (a*x))| +
          |(4*x^2-2)*φ (a*x)| := abs_add_le _ _
      _ ≤ (|a^2*deriv (deriv φ) (a*x)| + |4*x*(a*deriv φ (a*x))|) +
          |(4*x^2-2)*φ (a*x)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (B+4*|x| * B)+(4*x^2+2)*B := by
        rw [abs_mul (4*x), abs_mul (4:ℝ), abs_mul (4*x^2-2), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
        exact add_le_add (add_le_add htwo (mul_le_mul_of_nonneg_left hone (by positivity)))
          (mul_le_mul hquad hzero (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith only [hBx,hB,hBsq]
  refine ⟨?_,?_,?_⟩
  · rw [f₀, abs_mul, abs_of_nonneg hg, major]
    exact mul_le_mul_of_nonneg_right hp₀ hg
  · rw [f₁, abs_mul, abs_of_nonneg hg, major]
    exact mul_le_mul_of_nonneg_right hp₁ hg
  · rw [f₂, abs_mul, abs_of_nonneg hg, major]
    exact mul_le_mul_of_nonneg_right hp₂ hg

private theorem eventually_zero (φ : ℝ → ℝ)
    (hs : tsupport φ ⊆ {x : ℝ | 1/2 < |x| ∧ |x| ≤ 2}) (x : ℝ) :
    ∀ᶠ k : ℕ in atTop, f₀ φ (scale k) x = 0 ∧ f₂ φ (scale k) x = 0 := by
  have hpow : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx : Tendsto (fun k => scale k * x) atTop (𝓝 0) := by
    simpa using hpow.mul_const x
  have habs : Tendsto (fun k => |scale k*x|) atTop (𝓝 0) := by simpa using hx.abs
  have hlt : ∀ᶠ k in atTop, |scale k*x| < 1/2 :=
    habs.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlt] with k hk
  let z := scale k*x
  have hφ : z ∉ tsupport φ := fun h => (not_lt_of_ge hk.le) (hs h).1
  have hφ' : z ∉ tsupport (deriv φ) := fun h => hφ (tsupport_deriv_subset h)
  have hz₀ : φ z = 0 := image_eq_zero_of_notMem_tsupport hφ
  have hz₁ : deriv φ z = 0 := deriv_of_notMem_tsupport hφ
  have hz₂ : deriv (deriv φ) z = 0 := deriv_of_notMem_tsupport hφ'
  change φ z*gauss x = 0 ∧
    ((scale k)^2*deriv (deriv φ) z - 4*x*(scale k*deriv φ z) + (4*x^2-2)*φ z)*gauss x = 0
  simp [hz₀,hz₁,hz₂]

private theorem norm_fourier_le (g : ℝ → ℂ) (x : ℝ) : ‖𝓕 g x‖ ≤ ∫ y, ‖g y‖ := by
  rw [Real.fourier_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])

private theorem frequency_bound (f : ℝ → ℂ) (hf : Integrable f) (hf₁ : Integrable (deriv f))
    (hf₂ : Integrable (deriv (deriv f))) (hd₁ : Differentiable ℝ f)
    (hd₂ : Differentiable ℝ (deriv f)) (x : ℝ) :
    x^2*‖𝓕 f x‖ ≤ (∫ y, ‖deriv (deriv f) y‖) / (2*Real.pi)^2 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
  have hc : ‖c‖ = 2*Real.pi*|x| := by
    simp [c, Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  have h₁ : 𝓕 (deriv f) x = c • 𝓕 f x := congrFun (Real.fourier_deriv hf hd₁ hf₁) x
  have h₂ : 𝓕 (deriv (deriv f)) x = c • 𝓕 (deriv f) x :=
    congrFun (Real.fourier_deriv hf₁ hd₂ hf₂) x
  have H := norm_fourier_le (deriv (deriv f)) x
  rw [h₂, h₁, norm_smul, norm_smul, hc] at H
  apply (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^2)).2
  calc
    _ = |x|^2 * ‖𝓕 f x‖ * (2*Real.pi)^2 := by rw [sq_abs]
    _ = (2*Real.pi*|x|) * ((2*Real.pi*|x|) * ‖𝓕 f x‖) := by ring
    _ ≤ _ := H

private theorem fourierBound (f : ℝ → ℂ) (hf : Integrable f) (hf₁ : Integrable (deriv f))
    (hf₂ : Integrable (deriv (deriv f))) (hd₁ : Differentiable ℝ f)
    (hd₂ : Differentiable ℝ (deriv f)) :
    eLpNorm (𝓕 f) 1 volume ≤ ENNReal.ofReal
      (((∫ x, ‖f x‖) + (∫ x, ‖deriv (deriv f) x‖) / (2*Real.pi)^2) *
        ∫ x : ℝ, (1+x^2)⁻¹) := by
  let A := ∫ x, ‖f x‖
  let B := (∫ x, ‖deriv (deriv f) x‖) / (2*Real.pi)^2
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  have hB : 0 ≤ B := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (sq_nonneg _)
  have hpoint (x : ℝ) : ‖𝓕 f x‖ ≤ (A+B)*(1+x^2)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have h := add_le_add (norm_fourier_le f x) (frequency_bound f hf hf₁ hf₂ hd₁ hd₂ x)
    dsimp [A] at h ⊢
    linarith only [h]
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((A+B)*(1+x^2)⁻¹) := by
      apply lintegral_mono
      intro x
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hpoint x)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul (A+B))
        (Eventually.of_forall (fun x => mul_nonneg (add_nonneg hA hB) (by positivity))),
        integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_78067.main := by
  intro φ hφ hc hs hφrange
  have h₁ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  have h₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := ContDiff.deriv' (by simpa using h₁)
  obtain ⟨C₁,hC₁,hbound₁⟩ := compact_bound _ h₁.continuous hc.deriv
  obtain ⟨C₂,hC₂,hbound₂⟩ := compact_bound _ h₂.continuous hc.deriv.deriv
  let B := 1+C₁+C₂
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hm := major_int B
  have hm₀ (k x) := all_bounded φ (scale k) B (scale_le k).1 (scale_le k).2 hB
      (fun z => by rw [abs_of_nonneg (hφrange z).1]; dsimp [B]; linarith [(hφrange z).2])
      (fun z => by dsimp [B]; linarith [hbound₁ z])
      (fun z => by dsimp [B]; linarith [hbound₂ z]) x
  let U₀ k := complexify (f₀ φ (scale k))
  let U₁ k := complexify (f₁ φ (scale k))
  let U₂ k := complexify (f₂ φ (scale k))
  have hD₀ (k x) : HasDerivAt (U₀ k) (U₁ k x) x := (derivs φ hφ (scale k) x).1.ofReal_comp
  have hD₁ (k x) : HasDerivAt (U₁ k) (U₂ k x) x := (derivs φ hφ (scale k) x).2.ofReal_comp
  have hD₀eq (k) : deriv (U₀ k) = U₁ k := funext (fun x => (hD₀ k x).deriv)
  have hD₁eq (k) : deriv (U₁ k) = U₂ k := funext (fun x => (hD₁ k x).deriv)
  have hC₀ (k) : Continuous (U₀ k) := continuous_iff_continuousAt.mpr (fun x => (hD₀ k x).continuousAt)
  have hC₁' (k) : Continuous (U₁ k) := continuous_iff_continuousAt.mpr (fun x => (hD₁ k x).continuousAt)
  have hC₂' (k) : Continuous (U₂ k) := by
    change Continuous (fun x : ℝ => ((f₂ φ (scale k) x : ℝ) : ℂ))
    refine Complex.continuous_ofReal.comp ?_
    unfold f₂ gauss
    have hc : Continuous (fun x : ℝ => scale k * x) := continuous_const.mul continuous_id
    exact ((((h₂.continuous.comp hc).const_mul ((scale k)^2)).sub
      ((continuous_id.const_mul 4).mul ((h₁.continuous.comp hc).const_mul (scale k)))).add
      ((((continuous_id.pow 2).const_mul 4).sub continuous_const).mul
        (hφ.continuous.comp hc))).mul ((continuous_id.pow 2).neg.rexp)
  have hM₀ (k x) : ‖U₀ k x‖ ≤ major B x := by
    simpa [U₀, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).1
  have hM₁ (k x) : ‖U₁ k x‖ ≤ major B x := by
    simpa [U₁, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).2.1
  have hM₂ (k x) : ‖U₂ k x‖ ≤ major B x := by
    simpa [U₂, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).2.2
  have hI₀ (k) : Integrable (U₀ k) := hm.mono' (hC₀ k).aestronglyMeasurable (Eventually.of_forall (hM₀ k))
  have hI₁ (k) : Integrable (U₁ k) := hm.mono' (hC₁' k).aestronglyMeasurable (Eventually.of_forall (hM₁ k))
  have hI₂ (k) : Integrable (U₂ k) := hm.mono' (hC₂' k).aestronglyMeasurable (Eventually.of_forall (hM₂ k))
  have hdct (U : ℕ → ℝ → ℂ) (hcU : ∀ k, Continuous (U k))
      (hbU : ∀ k x, ‖U k x‖ ≤ major B x) (hzU : ∀ x, ∀ᶠ k in atTop, U k x = 0) :
      Tendsto (fun k => ∫ x, ‖U k x‖) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun k x => ‖U k x‖) (f := fun _ => 0) (major B)
      (Eventually.of_forall (fun k => (hcU k).norm.aestronglyMeasurable))
      (Eventually.of_forall (fun k => Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbU k x))) hm
      (Eventually.of_forall (fun x => tendsto_const_nhds.congr' ((hzU x).mono
        (fun k hk => by simp [hk]))))
    simpa using hh
  have hL₀ := hdct U₀ hC₀ hM₀ (fun x => (eventually_zero φ hs x).mono
    (fun k hk => by simp [U₀, complexify, hk.1]))
  have hL₂ := hdct U₂ hC₂' hM₂ (fun x => (eventually_zero φ hs x).mono
    (fun k hk => by simp [U₂, complexify, hk.2]))
  let bound (k : ℕ) := ((∫ x, ‖U₀ k x‖) + (∫ x, ‖U₂ k x‖) / (2*Real.pi)^2) *
    ∫ x : ℝ, (1+x^2)⁻¹
  have ht : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound, zero_div, add_zero, zero_mul] using
      ((hL₀.add (hL₂.div_const ((2*Real.pi)^2))).mul_const (∫ x : ℝ, (1+x^2)⁻¹))
  have ht' : Tendsto (fun k => ENNReal.ofReal (bound k)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
  · intro k
    exact bot_le
  · intro k
    change eLpNorm (𝓕 (truncGauss φ k)) 1 volume ≤ ENNReal.ofReal (bound k)
    rw [trunc_eq]
    change eLpNorm (𝓕 (U₀ k)) 1 volume ≤ _
    have hb := fourierBound (U₀ k) (hI₀ k) (by rw [hD₀eq]; exact hI₁ k)
      (by rw [hD₀eq, hD₁eq]; exact hI₂ k)
      (fun x => (hD₀ k x).differentiableAt)
      (by rw [hD₀eq]; exact fun x => (hD₁ k x).differentiableAt)
    rwa [hD₀eq,hD₁eq] at hb
