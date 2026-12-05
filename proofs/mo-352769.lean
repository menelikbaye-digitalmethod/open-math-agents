import OMAStatements.S_mo_352769

open OMA.S_mo_352769 MeasureTheory Filter Topology Complex Real
open scoped FourierTransform RealInnerProductSpace

/-! ### Elementary integral helpers -/

private lemma inner_real (x y : ℝ) : ⟪x, y⟫ = y * x := by
  simp [RCLike.inner_apply]

private lemma integral_eq_Iic_add_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (h1 : IntegrableOn F (Set.Iic 0) volume) (h2 : IntegrableOn F (Set.Ioi 0) volume) :
    ∫ x : ℝ, F x = (∫ x in Set.Iic (0 : ℝ), F x) + ∫ x in Set.Ioi (0 : ℝ), F x := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]

private lemma integral_even_eq_two_mul_Ioi {F : ℝ → ℝ} (hF : Integrable F volume)
    (heven : ∀ u : ℝ, F (-u) = F u) :
    ∫ u : ℝ, F u = 2 * ∫ u in Set.Ioi (0 : ℝ), F u := by
  rw [integral_eq_Iic_add_Ioi hF.integrableOn hF.integrableOn]
  have hneg : ∫ u in Set.Iic (0 : ℝ), F u = ∫ u in Set.Ioi (0 : ℝ), F u := by
    have h1 := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := F)
    simp only [neg_zero] at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => heven u
  rw [hneg, two_mul]

private lemma integral_scale_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    ∫ ξ : ℝ, F (2 * Real.pi * ξ) = (2 * Real.pi)⁻¹ • ∫ u : ℝ, F u := by
  have h := Measure.integral_comp_mul_left (g := F) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos)] at h
  exact h

private lemma laplace_neg_im (f : ℝ → ℝ) (b u : ℝ) :
    laplace f ((b : ℂ) + ((-u : ℝ) : ℂ) * I) =
      starRingEnd ℂ (laplace f ((b : ℂ) + (u : ℂ) * I)) := by
  unfold laplace
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I]

private lemma laplace_re_even (f : ℝ → ℝ) (b u : ℝ) :
    (laplace f ((b : ℂ) + ((-u : ℝ) : ℂ) * I)).re =
      (laplace f ((b : ℂ) + (u : ℂ) * I)).re := by
  rw [laplace_neg_im, Complex.conj_re]

private lemma laplace_im_odd (f : ℝ → ℝ) (b u : ℝ) :
    (laplace f ((b : ℂ) + ((-u : ℝ) : ℂ) * I)).im =
      -(laplace f ((b : ℂ) + (u : ℂ) * I)).im := by
  rw [laplace_neg_im, Complex.conj_im]

private lemma fourier_causal_eq_laplace {f : ℝ → ℝ} (hf_causal : ∀ x < 0, f x = 0)
    (b : ℝ) (hint : Integrable (fun τ : ℝ => Real.exp (-b * τ) * f τ) volume) (ξ : ℝ) :
    𝓕 (fun τ : ℝ => ((Real.exp (-b * τ) * f τ : ℝ) : ℂ)) ξ =
      laplace f ((b : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := by
  rw [Real.fourier_eq']
  have hintC : Integrable (fun τ : ℝ => ((Real.exp (-b * τ) * f τ : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint
  have hint_ker : Integrable (fun τ : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪τ, ξ⟫ : ℝ) : ℂ) * I) •
        ((Real.exp (-b * τ) * f τ : ℝ) : ℂ)) volume := by
    have h1 := (Real.fourierIntegral_convergent_iff (f := fun τ : ℝ =>
      ((Real.exp (-b * τ) * f τ : ℝ) : ℂ)) ξ).mpr hintC
    simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using h1
  rw [integral_eq_Iic_add_Ioi hint_ker.integrableOn hint_ker.integrableOn]
  have hleft : ∫ τ in Set.Iic (0 : ℝ),
      Complex.exp (((-2 * Real.pi * ⟪τ, ξ⟫ : ℝ) : ℂ) * I) •
        ((Real.exp (-b * τ) * f τ : ℝ) : ℂ) = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
    simp [hf_causal τ hτ]
  rw [hleft, zero_add]
  unfold laplace
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  rw [smul_eq_mul, Complex.ofReal_mul (Real.exp (-b * τ)) (f τ), Complex.ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  simp only [inner_real, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

private lemma bromwich_at_point {f : ℝ → ℝ} (hf_causal : ∀ x < 0, f x = 0)
    (b : ℝ) (hint_f : Integrable (fun τ : ℝ => Real.exp (-b * τ) * f τ) volume)
    (hint_L : Integrable (fun u : ℝ => laplace f ((b : ℂ) + (u : ℂ) * I)) volume)
    {x : ℝ} (hcont : ContinuousAt (fun τ : ℝ => Real.exp (-b * τ) * f τ) x) :
    ((Real.exp (-b * x) * f x : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * I) * laplace f ((b : ℂ) + (u : ℂ) * I) := by
  let g : ℝ → ℂ := fun τ => ((Real.exp (-b * τ) * f τ : ℝ) : ℂ)
  have hg_int : Integrable g volume := Complex.ofRealCLM.integrable_comp hint_f
  have hg_cont : ContinuousAt g x := Complex.continuous_ofReal.continuousAt.comp hcont
  have hFg_eq : 𝓕 g = fun ξ => laplace f ((b : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := by
    ext ξ
    exact fourier_causal_eq_laplace hf_causal b hint_f ξ
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg_eq]
    exact hint_L.comp_mul_left' Real.two_pi_pos.ne'
  have hinv := hg_int.fourierInv_fourier_eq hFg_int hg_cont
  change g x = _
  rw [← hinv, Real.fourierInv_eq', hFg_eq]
  have hstep :
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) •
          laplace f ((b : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)) =
      ∫ ξ : ℝ, (fun u : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * I) *
          laplace f ((b : ℂ) + (u : ℂ) * I)) (2 * Real.pi * ξ) := by
    congr 1; ext ξ
    rw [smul_eq_mul]
    congr 2
    simp only [inner_real, Complex.ofReal_mul]
    ring
  rw [hstep, integral_scale_two_pi (F := fun u : ℝ =>
    Complex.exp (((u * x : ℝ) : ℂ) * I) * laplace f ((b : ℂ) + (u : ℂ) * I)), Complex.real_smul]
  push_cast
  ring

private lemma bromwich_real_split {f : ℝ → ℝ} (hf_causal : ∀ x < 0, f x = 0)
    (b : ℝ) (hint_f : Integrable (fun τ : ℝ => Real.exp (-b * τ) * f τ) volume)
    (hint_L : Integrable (fun u : ℝ => laplace f ((b : ℂ) + (u : ℂ) * I)) volume)
    {x : ℝ} (hcont : ContinuousAt (fun τ : ℝ => Real.exp (-b * τ) * f τ) x) :
    Real.exp (-b * x) * f x =
      (1 / Real.pi) *
        (∫ u in Set.Ioi (0 : ℝ), (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * x)) -
      (1 / Real.pi) *
        (∫ u in Set.Ioi (0 : ℝ), (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * x)) := by
  have hC := bromwich_at_point hf_causal b hint_f hint_L hcont
  have hint_prod : Integrable (fun u : ℝ =>
      Complex.exp (((u * x : ℝ) : ℂ) * I) * laplace f ((b : ℂ) + (u : ℂ) * I)) volume := by
    refine hint_L.bdd_mul (c := 1) ?_ (ae_of_all _ fun u => ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  have hcoef : (1 / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcoef, Complex.re_ofReal_mul] at hre
  have hint_re : (∫ u : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * I) *
        laplace f ((b : ℂ) + (u : ℂ) * I)).re =
      ∫ u : ℝ, ((laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * x) -
        (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * x)) := by
    change RCLike.re (∫ u : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * I) *
        laplace f ((b : ℂ) + (u : ℂ) * I)) = _
    rw [← integral_re hint_prod]
    congr 1; ext u
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [hint_re] at hre
  have hint_cos : Integrable (fun u : ℝ =>
      (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * x)) volume := by
    have hre_int : Integrable (fun u : ℝ => (laplace f ((b : ℂ) + (u : ℂ) * I)).re) volume :=
      Complex.reCLM.integrable_comp hint_L
    refine (hre_int.bdd_mul (c := 1)
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).congr
      (ae_of_all _ fun u => mul_comm _ _)
  have hint_sin : Integrable (fun u : ℝ =>
      (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * x)) volume := by
    have him_int : Integrable (fun u : ℝ => (laplace f ((b : ℂ) + (u : ℂ) * I)).im) volume :=
      Complex.imCLM.integrable_comp hint_L
    refine (him_int.bdd_mul (c := 1)
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).congr
      (ae_of_all _ fun u => mul_comm _ _)
  rw [integral_sub hint_cos hint_sin] at hre
  have hcos_even : ∀ u : ℝ,
      (laplace f ((b : ℂ) + ((-u : ℝ) : ℂ) * I)).re * Real.cos ((-u) * x) =
        (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * x) := by
    intro u
    rw [laplace_re_even, neg_mul, Real.cos_neg]
  have hsin_even : ∀ u : ℝ,
      (laplace f ((b : ℂ) + ((-u : ℝ) : ℂ) * I)).im * Real.sin ((-u) * x) =
        (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * x) := by
    intro u
    rw [laplace_im_odd, neg_mul u x, Real.sin_neg, neg_mul, mul_neg, neg_neg]
  rw [integral_even_eq_two_mul_Ioi hint_cos hcos_even,
    integral_even_eq_two_mul_Ioi hint_sin hsin_even] at hre
  rw [hre]
  ring

/-! ### Part 1: General Bromwich complex, cosine, and sine inversion formulas -/

private lemma part_1 :
    ∀ (f : ℝ → ℝ) (b t : ℝ),
      (∀ x < 0, f x = 0) →
      0 < t →
      ContinuousAt f t →
      Integrable (fun τ : ℝ => Real.exp (-b * τ) * f τ) volume →
      Integrable (fun u : ℝ => laplace f ((b : ℂ) + (u : ℂ) * I)) volume →
      ((f t : ℂ) =
        ((Real.exp (b * t) : ℂ) / (2 * Real.pi)) *
          ∫ u : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * I) *
            laplace f ((b : ℂ) + (u : ℂ) * I)) ∧
      (f t =
        (2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ),
            (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * t)) ∧
      (f t =
        -(2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ),
            (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * t)) := by
  intro f b t hf_causal ht hcont hint_f hint_L
  have hcont_pos : ContinuousAt (fun τ : ℝ => Real.exp (-b * τ) * f τ) t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul hcont
  have hcont_neg : ContinuousAt (fun τ : ℝ => Real.exp (-b * τ) * f τ) (-t) := by
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds (neg_lt_zero.mpr ht)] with τ hτ
    simp [hf_causal τ hτ]
  have hposC := bromwich_at_point hf_causal b hint_f hint_L hcont_pos
  have hposR := bromwich_real_split hf_causal b hint_f hint_L hcont_pos
  have hnegR := bromwich_real_split hf_causal b hint_f hint_L hcont_neg
  have hneg_zero : Real.exp (-b * (-t)) * f (-t) = 0 := by
    simp [hf_causal (-t) (neg_lt_zero.mpr ht)]
  rw [hneg_zero] at hnegR
  have hcos_neg : (∫ u in Set.Ioi (0 : ℝ),
      (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * (-t))) =
      ∫ u in Set.Ioi (0 : ℝ),
        (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [mul_neg, Real.cos_neg]
  have hsin_neg : (∫ u in Set.Ioi (0 : ℝ),
      (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * (-t))) =
      -∫ u in Set.Ioi (0 : ℝ),
        (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [mul_neg, Real.sin_neg, mul_neg]
  rw [hcos_neg, hsin_neg] at hnegR
  have hexp_cancel : Real.exp (b * t) * Real.exp (-b * t) = 1 := by
    rw [← Real.exp_add]; simp
  let C := ∫ u in Set.Ioi (0 : ℝ), (laplace f ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * t)
  let S := ∫ u in Set.Ioi (0 : ℝ), (laplace f ((b : ℂ) + (u : ℂ) * I)).im * Real.sin (u * t)
  have hposR' : Real.exp (-b * t) * f t = (1 / Real.pi) * C - (1 / Real.pi) * S := hposR
  have hnegR' : 0 = (1 / Real.pi) * C + (1 / Real.pi) * S := by
    simpa only [mul_neg, sub_neg_eq_add] using hnegR
  refine ⟨?_, ?_, ?_⟩
  · have hmul := congrArg (fun z : ℂ => (Real.exp (b * t) : ℂ) * z) hposC
    rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, hexp_cancel,
      Complex.ofReal_one, one_mul] at hmul
    rw [hmul]
    ring
  · have hadd : Real.exp (-b * t) * f t = (2 / Real.pi) * C := by
      have : (2 / Real.pi) * C = (1 / Real.pi) * C + (1 / Real.pi) * C := by ring
      linarith
    calc f t = Real.exp (b * t) * (Real.exp (-b * t) * f t) := by
            rw [← mul_assoc, hexp_cancel, one_mul]
      _ = (2 * Real.exp (b * t) / Real.pi) * C := by
            rw [hadd]; ring
  · have hsub : Real.exp (-b * t) * f t = -(2 / Real.pi) * S := by
      have : -(2 / Real.pi) * S = -((1 / Real.pi) * S) - (1 / Real.pi) * S := by ring
      linarith
    calc f t = Real.exp (b * t) * (Real.exp (-b * t) * f t) := by
            rw [← mul_assoc, hexp_cancel, one_mul]
      _ = -(2 * Real.exp (b * t) / Real.pi) * S := by
            rw [hsub]; ring

/-! ### Part 2 & Part 3: OP's exponential example $f(t) = e^{-a t} \mathbf{1}_{[0,\infty)}(t)$ -/

private lemma laplace_causalExp {a b : ℝ} (hba : -a < b) (u : ℝ) :
    laplace (causalExp a) ((b : ℂ) + (u : ℂ) * I) =
      1 / (((b + a : ℝ) : ℂ) + (u : ℂ) * I) := by
  unfold laplace
  have hc : 0 < b + a := by linarith
  have hcongr : ∫ τ in Set.Ioi (0 : ℝ),
        (causalExp a τ : ℂ) * Complex.exp (-((b : ℂ) + (u : ℂ) * I) * (τ : ℂ)) =
      ∫ τ in Set.Ioi (0 : ℝ), Complex.exp ((-(((b + a : ℝ) : ℂ) + (u : ℂ) * I)) * (τ : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    simp only [causalExp, hτ0, ↓reduceIte, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcongr]
  have hre : (-(((b + a : ℝ) : ℂ) + (u : ℂ) * I)).re < 0 := by
    simp; linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

private lemma laplace_causalExp_re {a b : ℝ} (hba : -a < b) (u : ℝ) :
    (laplace (causalExp a) ((b : ℂ) + (u : ℂ) * I)).re =
      (b + a) / ((b + a) ^ 2 + u ^ 2) := by
  rw [laplace_causalExp hba u, one_div, Complex.inv_re]
  simp [Complex.normSq_apply, sq]

private lemma fourier_two_sided_exp {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((Real.exp (-c * |x|) : ℝ) : ℂ)) ξ =
      (((2 * c / (c ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) := by
  rw [Real.fourier_eq']
  have hker_Ioi : IntegrableOn (fun x : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
        ((Real.exp (-c * |x|) : ℝ) : ℂ)) (Set.Ioi 0) volume := by
    have h1 := integrableOn_exp_mul_complex_Ioi
      (a := -((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)) (by simp [hc]) 0
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [abs_of_nonneg hx0, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [inner_real, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  have hker_Iic : IntegrableOn (fun x : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
        ((Real.exp (-c * |x|) : ℝ) : ℂ)) (Set.Iic 0) volume := by
    have h1 := integrableOn_exp_mul_complex_Iic
      (a := (c : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) (by simp [hc]) 0
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp only
    have hx0 : x ≤ 0 := hx
    rw [abs_of_nonpos hx0, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [inner_real, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  rw [integral_eq_Iic_add_Ioi hker_Iic hker_Ioi]
  have hIoi : (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
          ((Real.exp (-c * |x|) : ℝ) : ℂ)) =
      1 / ((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := by
    have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
          ((Real.exp (-c * |x|) : ℝ) : ℂ)) =
        ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp ((-((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)) * (x : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_nonneg (le_of_lt hx), smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [inner_real, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    rw [hcongr, integral_exp_mul_complex_Ioi (by simp [hc]) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have hIic : (∫ x in Set.Iic (0 : ℝ),
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
          ((Real.exp (-c * |x|) : ℝ) : ℂ)) =
      1 / ((c : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := by
    have hcongr : (∫ x in Set.Iic (0 : ℝ),
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
          ((Real.exp (-c * |x|) : ℝ) : ℂ)) =
        ∫ x in Set.Iic (0 : ℝ),
          Complex.exp (((c : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) * (x : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      rw [abs_of_nonpos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [inner_real, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    rw [hcongr, integral_exp_mul_complex_Iic (by simp [hc]) 0]
    simp
  rw [hIic, hIoi]
  have hne1 : ((c : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne2 : ((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hprod : ((c : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I) *
      ((c : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) =
      ((c ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [div_add_div _ _ hne1 hne2, hprod, Complex.ofReal_div]
  congr 1
  push_cast
  ring

private lemma cosine_lorentzian_integral {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (2 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), (c / (c ^ 2 + u ^ 2)) * Real.cos (u * t) =
      Real.exp (-c * t) := by
  let h : ℝ → ℂ := fun x => ((Real.exp (-c * |x|) : ℝ) : ℂ)
  have hh_cont : Continuous h :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hh_int : Integrable h volume := by
    have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun
        (fun x hx => by rw [abs_of_nonneg (le_of_lt hx)]) measurableSet_Ioi
    have hIic : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic hc 0).congr_fun
        (fun x hx => by rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
    have hR : Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hIic.union hIoi
    exact Complex.ofRealCLM.integrable_comp hR
  have hFh_eq : 𝓕 h = fun ξ => (((2 * c / (c ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) := by
    ext ξ
    exact fourier_two_sided_exp hc ξ
  have hint_lor : Integrable (fun u : ℝ => 2 * c / (c ^ 2 + u ^ 2)) volume := by
    have h1 : Integrable (fun u : ℝ => (1 + (c⁻¹ * u) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
    refine (h1.const_mul (2 / c)).congr (ae_of_all _ fun u => ?_)
    field_simp [hc.ne']
  have hFh_int : Integrable (𝓕 h) volume := by
    rw [hFh_eq]
    exact Complex.ofRealCLM.integrable_comp (hint_lor.comp_mul_left' Real.two_pi_pos.ne')
  have hinv := hh_cont.fourierInv_fourier_eq hh_int hFh_int
  have hpt := congrFun hinv t
  rw [Real.fourierInv_eq', hFh_eq] at hpt
  have hstep :
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ⟪ξ, t⟫ : ℝ) : ℂ) * I) •
          (((2 * c / (c ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ))) =
      ∫ ξ : ℝ, (fun u : ℝ => Complex.exp (((u * t : ℝ) : ℂ) * I) *
          (((2 * c / (c ^ 2 + u ^ 2) : ℝ) : ℂ))) (2 * Real.pi * ξ) := by
    congr 1; ext ξ
    rw [smul_eq_mul]
    congr 2
    simp only [inner_real, Complex.ofReal_mul]
    ring
  rw [hstep, integral_scale_two_pi (F := fun u : ℝ =>
    Complex.exp (((u * t : ℝ) : ℂ) * I) * (((2 * c / (c ^ 2 + u ^ 2) : ℝ) : ℂ))),
    Complex.real_smul] at hpt
  have hint_prod : Integrable (fun u : ℝ =>
      Complex.exp (((u * t : ℝ) : ℂ) * I) * (((2 * c / (c ^ 2 + u ^ 2) : ℝ) : ℂ))) volume := by
    refine (Complex.ofRealCLM.integrable_comp hint_lor).bdd_mul (c := 1) ?_
      (ae_of_all _ fun u => by rw [Complex.norm_exp_ofReal_mul_I])
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  have hre := congrArg Complex.re hpt
  simp only [h, abs_of_pos ht, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  have hre_int : (∫ u : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * I) *
        (((2 * c / (c ^ 2 + u ^ 2) : ℝ) : ℂ))).re =
      ∫ u : ℝ, (2 * c / (c ^ 2 + u ^ 2)) * Real.cos (u * t) := by
    change RCLike.re (∫ u : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * I) *
        (((2 * c / (c ^ 2 + u ^ 2) : ℝ) : ℂ))) = _
    rw [← integral_re hint_prod]
    congr 1; ext u
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hre_int] at hre
  have hint_cos : Integrable (fun u : ℝ => (2 * c / (c ^ 2 + u ^ 2)) * Real.cos (u * t)) volume :=
    (hint_lor.bdd_mul (c := 1)
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).congr
      (ae_of_all _ fun u => mul_comm _ _)
  have heven : ∀ u : ℝ, (2 * c / (c ^ 2 + (-u) ^ 2)) * Real.cos ((-u) * t) =
      (2 * c / (c ^ 2 + u ^ 2)) * Real.cos (u * t) := by
    intro u
    rw [neg_sq, neg_mul, Real.cos_neg]
  rw [integral_even_eq_two_mul_Ioi hint_cos heven] at hre
  have hfactor : (∫ u in Set.Ioi (0 : ℝ), (2 * c / (c ^ 2 + u ^ 2)) * Real.cos (u * t)) =
      2 * ∫ u in Set.Ioi (0 : ℝ), (c / (c ^ 2 + u ^ 2)) * Real.cos (u * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hfactor] at hre
  rw [← hre, mul_inv]
  ring

private lemma part_2 :
    ∀ (a b : ℝ), -a < b →
      (∀ u : ℝ,
        laplace (causalExp a) ((b : ℂ) + (u : ℂ) * I) =
          1 / (((b + a : ℝ) : ℂ) + (u : ℂ) * I) ∧
        (laplace (causalExp a) ((b : ℂ) + (u : ℂ) * I)).re =
          (b + a) / ((b + a) ^ 2 + u ^ 2)) ∧
      (∀ t : ℝ, 0 < t →
        (2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ),
            (laplace (causalExp a) ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * t) =
          Real.exp (-a * t)) := by
  intro a b hba
  refine ⟨fun u => ⟨laplace_causalExp hba u, laplace_causalExp_re hba u⟩, fun t ht => ?_⟩
  have hcongr : (∫ u in Set.Ioi (0 : ℝ),
      (laplace (causalExp a) ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * t)) =
      ∫ u in Set.Ioi (0 : ℝ), ((b + a) / ((b + a) ^ 2 + u ^ 2)) * Real.cos (u * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [laplace_causalExp_re hba u]
  rw [hcongr]
  have hlor := cosine_lorentzian_integral (c := b + a) (t := t) (by linarith) ht
  calc (2 * Real.exp (b * t) / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ), ((b + a) / ((b + a) ^ 2 + u ^ 2)) * Real.cos (u * t)
      = Real.exp (b * t) * ((2 / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ), ((b + a) / ((b + a) ^ 2 + u ^ 2)) * Real.cos (u * t)) := by ring
    _ = Real.exp (b * t) * Real.exp (-(b + a) * t) := by rw [hlor]
    _ = Real.exp (-a * t) := by rw [← Real.exp_add]; congr 1; ring

private lemma part_3 :
    ∀ (b t : ℝ), -3 < b → 0 < t →
      (2 * Real.exp (b * t) / Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), ((b + 3) / ((b + 3) ^ 2 + u ^ 2)) * Real.cos (u * t) =
        Real.exp (-3 * t) := by
  intro b t hb ht
  have h := (part_2 3 b hb).2 t ht
  have hcongr : (∫ u in Set.Ioi (0 : ℝ),
      (laplace (causalExp 3) ((b : ℂ) + (u : ℂ) * I)).re * Real.cos (u * t)) =
      ∫ u in Set.Ioi (0 : ℝ), ((b + 3) / ((b + 3) ^ 2 + u ^ 2)) * Real.cos (u * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [laplace_causalExp_re hb u]
  rwa [hcongr] at h

theorem OMA.solution : type_of% @OMA.S_mo_352769.main :=
  ⟨part_1, part_2, part_3⟩
