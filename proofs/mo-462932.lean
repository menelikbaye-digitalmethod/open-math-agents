import OMAStatements.S_mo_462932

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Complex

open OMA.S_mo_462932

variable {n : ℕ} [NeZero n]

private theorem npos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

private noncomputable def reverseAt (k : ZMod n) : ZMod n ≃ ZMod n where
  toFun i := k-i
  invFun i := k-i
  left_inv i := sub_sub_cancel k i
  right_inv i := sub_sub_cancel k i

private theorem scale_normal (c : Vec n) :
    (standard n).map (fun x ↦ ∑ i, c i*x i) =
      gaussianReal 0 ((∑ i, (c i)^2).toNNReal) := by
  let f (i : ZMod n) (x : ℝ) := c i*x
  have hI : iIndepFun (fun i (ω : Vec n) ↦ f i (ω i)) (standard n) :=
    iIndepFun_pi (fun i ↦ (show Measurable (f i) by dsimp [f]; fun_prop).aemeasurable)
  have hM (i : ZMod n) : (standard n).map (fun ω ↦ f i (ω i)) =
      gaussianReal 0 ((c i)^2).toNNReal := by
    have H := (measurePreserving_eval (fun _ : ZMod n ↦ gaussianReal 0 1) i).map_eq
    rw [show (fun ω : Vec n ↦ f i (ω i)) = f i ∘ (fun ω ↦ ω i) from rfl,
      ← Measure.map_map (by dsimp [f]; fun_prop) (by fun_prop), standard, H]
    simp [f,gaussianReal_map_const_mul]
    congr 1
    apply NNReal.eq
    simp [Real.coe_toNNReal _ (sq_nonneg _)]
  letI : IsProbabilityMeasure (standard n) := by unfold standard; infer_instance
  letI : IsProbabilityMeasure ((standard n).map (fun x ↦ ∑ i, c i*x i)) :=
    Measure.isProbabilityMeasure_map ((Finset.measurable_sum _ (fun i _ ↦
      (measurable_const (a := c i)).mul (measurable_pi_apply i))).aemeasurable)
  apply Measure.ext_of_charFun
  have H := hI.charFun_map_fun_sum_eq_prod (fun i ↦ (show Measurable (fun ω : Vec n ↦ f i (ω i)) by
    dsimp [f]; fun_prop).aemeasurable)
  change charFun ((standard n).map (fun x ↦ ∑ i, f i (x i))) = _
  rw [H]
  funext t
  simp only [Finset.prod_apply,hM,charFun_gaussianReal,ofReal_zero,mul_zero,zero_mul,zero_sub,
    ← Complex.exp_sum]
  congr 1
  simp only [Real.coe_toNNReal _ (sq_nonneg _),Real.coe_toNNReal _ (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    ofReal_sum,Finset.sum_neg_distrib,Finset.sum_div,Finset.sum_mul]

private theorem coordinate_given (x : Vec n) (k : ZMod n) :
    (standard n).map (fun y ↦ cyclicConvolution x y k) =
      gaussianReal 0 ((radialVariance x).toNNReal) := by
  let c (i : ZMod n) := x (k-i)/Real.sqrt n
  have hF (y : Vec n) : cyclicConvolution x y k = ∑ i, c i * y i := by
    unfold cyclicConvolution
    rw [Finset.sum_div]
    refine (Fintype.sum_equiv (reverseAt k) _ _ ?_)
    intro i
    change x i*y (k-i)/Real.sqrt n = x (k-(k-i))/Real.sqrt n*y (k-i)
    rw [sub_sub_cancel k i]
    ring
  have he : (∑ i, (c i)^2) = radialVariance x := by
    change (∑ i, (x (k-i)/Real.sqrt n)^2) = _
    simp only [div_pow, Real.sq_sqrt npos.le, ← Finset.sum_div,radialVariance]
    congr 1
    exact Fintype.sum_equiv (reverseAt k) _ _ (by intro i; rfl)
  rw [funext hF,scale_normal,he]

private theorem dc_single :
    (standard n).map (dc : Vec n → ℝ) = gaussianReal 0 1 := by
  have hF : (dc : Vec n → ℝ) = fun x ↦ ∑ i : ZMod n, (Real.sqrt n)⁻¹*x i := by
    funext x
    simp only [dc,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  rw [hF,scale_normal]
  have E : (∑ _i : ZMod n, ((Real.sqrt n)⁻¹)^2) = 1 := by
    simp only [inv_pow,Real.sq_sqrt npos.le,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    exact mul_inv_cancel₀ npos.ne'
  rw [E,Real.toNNReal_one]

private theorem dc_multiplicative (x y : Vec n) :
    dc (cyclicConvolution x y) = dc x * dc y := by
  unfold dc cyclicConvolution
  rw [← Finset.sum_div,Finset.sum_comm]
  have H (i : ZMod n) : (∑ k : ZMod n, x i * y (k-i)) = x i*∑ k : ZMod n, y k := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ (by intro j; rfl)
  simp_rw [H,← Finset.sum_mul]
  ring

private theorem dc_distribution (n : ℕ) [NeZero n] : dcLaw n = productNormal := by
  have H : (fun z : Vec n × Vec n ↦ dc (cyclicConvolution z.1 z.2)) =
      (fun z : ℝ×ℝ ↦ z.1*z.2) ∘ (Prod.map dc dc) :=
    funext (fun z ↦ dc_multiplicative z.1 z.2)
  have hd : Measurable (dc : Vec n → ℝ) := by unfold dc; fun_prop
  rw [dcLaw,H,← Measure.map_map (by fun_prop) (hd.prodMap hd), ← Measure.map_prod_map _ _ hd hd]
  rw [dc_single]
  rfl

private theorem square_gauss_integral (u : ℝ) (hu : u < 1/2) :
    (∫ x : ℝ, Real.exp (u*x^2) ∂(gaussianReal 0 1)) = (Real.sqrt (1-2*u))⁻¹ := by
  let b := 1/2-u
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hb : 0 < b := sub_pos.mpr hu
  have hc : 0 < c := by dsimp [c]; positivity
  have hForm (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (u*x^2) = c*Real.exp (-b*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,c]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul,hForm,integral_const_mul,integral_gaussian]
  have hpos : 0 < 1-2*u := by linarith
  have H : (c*Real.sqrt (Real.pi/b))^2 = ((Real.sqrt (1-2*u))⁻¹)^2 := by
    simp only [c,mul_pow,inv_pow,Real.sq_sqrt (show 0 ≤ Real.pi/b by positivity),
      Real.sq_sqrt hpos.le,Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]
    field_simp [Real.pi_ne_zero,hb.ne',hpos.ne']
    dsimp [b]
    ring
  exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp H

private theorem product_char (t : ℝ) :
    charFun productNormal t = ((Real.sqrt (1+t^2))⁻¹ : ℝ) := by
  rw [charFun_apply_real, productNormal, integral_map (by fun_prop) (by fun_prop)]
  have hInt : Integrable (fun z : ℝ×ℝ ↦ Complex.exp (↑t * ↑(z.1*z.2) * I))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with z
    simp [Complex.norm_exp,Complex.mul_re]
  rw [integral_prod _ hInt]
  have H (x : ℝ) : (∫ y : ℝ, Complex.exp (↑t * ↑(x*y) * I) ∂(gaussianReal 0 1)) =
      (Real.exp (-(t^2/2)*x^2) : ℝ) := by
    have e : (fun y : ℝ ↦ Complex.exp (↑t * ↑(x*y) * I)) =
        fun y : ℝ ↦ Complex.exp (↑(t*x) * ↑y * I) := by funext y; push_cast; ring
    rw [e, ← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [H]
  rw [integral_complex_ofReal, square_gauss_integral (-(t^2/2)) (by nlinarith [sq_nonneg t])]
  congr 2
  ring

private theorem gaussian_char_norm (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal m v) t‖ = Real.exp (-(v:ℝ)*t^2/2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  push_cast
  norm_num [Complex.mul_re, ← Complex.ofReal_pow] <;> ring

private theorem char_gap :
    0 < gapConstant ∧ ∀ (m : ℝ) (v : ℝ≥0),
      gapConstant ≤ max ‖charFun productNormal 1 - charFun (gaussianReal m v) 1‖
        ‖charFun productNormal 2 - charFun (gaussianReal m v) 2‖ := by
  let r := (Real.sqrt 2)⁻¹
  let s := (Real.sqrt 5)⁻¹
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 := by
    dsimp [r]
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2))
  have hr4 : r^4 = 1/4 := by
    dsimp [r]
    rw [inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : (1/4:ℝ) < s := by
    have H : Real.sqrt 5 < (4:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simpa [s,one_div] using (inv_lt_inv₀ (by norm_num : (0:ℝ)<4)
      (by positivity : 0 < Real.sqrt 5)).mpr H
  refine ⟨by unfold gapConstant; exact div_pos (sub_pos.mpr hs) (by norm_num), ?_⟩
  intro m v
  let a := ‖charFun (gaussianReal m v) 1‖
  let b := ‖charFun (gaussianReal m v) 2‖
  let D := max ‖charFun productNormal 1-charFun (gaussianReal m v) 1‖
    ‖charFun productNormal 2-charFun (gaussianReal m v) 2‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha : a ≤ 1 := norm_charFun_le_one 1
  have hb : b = a^4 := by
    dsimp [a,b]
    rw [gaussian_char_norm,gaussian_char_norm,← Real.exp_nat_mul]
    congr 1
    ring
  have h1 : ‖charFun productNormal 1‖ = r := by
    rw [product_char, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    norm_num [r]
  have h2 : ‖charFun productNormal 2‖ = s := by
    rw [product_char, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    norm_num [s]
  have d1 : |r-a| ≤ D := by
    have H := abs_norm_sub_norm_le (charFun productNormal 1) (charFun (gaussianReal m v) 1)
    rw [h1] at H
    exact H.trans (le_max_left _ _)
  have d2 : |s-b| ≤ D := by
    have H := abs_norm_sub_norm_le (charFun productNormal 2) (charFun (gaussianReal m v) 2)
    rw [h2] at H
    exact H.trans (le_max_right _ _)
  have H : |r^4-a^4| ≤ 4*|r-a| := by
    have E : r^4-a^4 = (r-a)*(r^3+r^2*a+r*a^2+a^3) := by ring
    have hp : 0 ≤ r^3+r^2*a+r*a^2+a^3 := by positivity
    rw [E,abs_mul,abs_of_nonneg hp, mul_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : r^3 ≤ 1 := by simpa using pow_le_pow_left₀ hr0 hr 3
    have h2 : a^3 ≤ 1 := by simpa using pow_le_pow_left₀ ha0 ha 3
    have h3 : r^2*a ≤ 1 := mul_le_one₀ (by simpa using pow_le_pow_left₀ hr0 hr 2) ha0 ha
    have h4 : r*a^2 ≤ 1 := mul_le_one₀ hr (sq_nonneg _) (by simpa using pow_le_pow_left₀ ha0 ha 2)
    linarith
  have h : s-1/4 ≤ 5*D := by
    rw [hb] at d2
    rw [hr4] at H
    linarith [(abs_le.mp d2).2,(abs_le.mp (H.trans (mul_le_mul_of_nonneg_left d1 (by norm_num)))).1]
  change (s-1/4)/5 ≤ D
  linarith

private theorem gauss_second : (∫ x : ℝ, x^2 ∂(gaussianReal 0 1)) = 1 := by
  have H := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ ↦ x) _ from measurable_id.aemeasurable),
    integral_id_gaussianReal, NNReal.coe_one] at H
  simpa using H

private theorem gauss_fourth : (∫ x : ℝ, x^4 ∂(gaussianReal 0 1)) = 3 := by
  let f (t : ℝ) := Real.exp (t^2/2)
  have hd (t : ℝ) : HasDerivAt f (t*f t) t := by
    have H := (((hasDerivAt_id t).pow 2).div_const 2).exp
    change HasDerivAt f (Real.exp (t^2/2)*((2:ℝ)*t^(2-1)*1/2)) t at H
    convert H using 1
    dsimp [f]
    norm_num
    ring
  have hd1 : deriv f = fun t ↦ t*f t := funext (fun t ↦ (hd t).deriv)
  have hd2 : deriv (fun t ↦ t*f t) = fun t ↦ (1+t^2)*f t := by
    funext t
    have H := ((hasDerivAt_id t).mul (hd t)).deriv
    change deriv (fun s ↦ s*f s) t = _ at H
    rw [H,id_eq]
    ring
  have hd3 : deriv (fun t ↦ (1+t^2)*f t) = fun t ↦ (3*t+t^3)*f t := by
    funext t
    have H := (((hasDerivAt_id t).pow 2).const_add 1 |>.mul (hd t)).deriv
    change deriv (fun s ↦ (1+s^2)*f s) t = _ at H
    rw [H]
    change (2*t^(2-1)*1)*f t + (1+t^2)*(t*f t) = _
    ring
  have hd4 : deriv (fun t ↦ (3*t+t^3)*f t) = fun t ↦ (3+6*t^2+t^4)*f t := by
    funext t
    have H := ((((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul (hd t)).deriv
    change deriv (fun s ↦ (3*s+s^3)*f s) t = _ at H
    rw [H]
    change (3*1+3*t^(3-1)*1)*f t + (3*t+t^3)*(t*f t) = _
    ring
  change (∫ x, ((fun x : ℝ ↦ x)^4) x ∂(gaussianReal 0 1)) = 3
  rw [← iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x)
    (μ := gaussianReal 0 1) (by simp) 4, mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add,NNReal.coe_one,one_mul]
  change iteratedDeriv 4 f 0 = 3
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,hd1,hd2,hd3,hd4]
  norm_num [f]

private theorem gauss_sq_mem : MemLp (fun x : ℝ ↦ x^2) 2 (gaussianReal 0 1) := by
  have H := (memLp_id_gaussianReal' (μ := 0) (v := 1) (p := 4) (by simp)).norm_rpow_div 2
  have E : (fun x : ℝ ↦ ‖id x‖ ^ (2:ℝ)) = fun x ↦ x^2 := by
    funext x
    simp [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [show (2:ℝ≥0∞).toReal = (2:ℝ) by norm_num, E, show (4:ℝ≥0∞)/2=2 by
    rw [show (4:ℝ≥0∞) = 2*2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]] at H
  exact H

set_option maxHeartbeats 800000 in
private theorem radial_moments (n : ℕ) [NeZero n] :
    Integrable (radialVariance (n := n)) (standard n) ∧
    (∫ x, radialVariance x ∂(standard n)) = 1 ∧
    Integrable (fun x : Vec n ↦ (radialVariance x-1)^2) (standard n) ∧
    (∫ x : Vec n, (radialVariance x-1)^2 ∂(standard n)) = (2:ℝ)/(n:ℝ) := by
  letI : IsProbabilityMeasure (standard n) := by unfold standard; infer_instance
  let μ := standard n
  let f (i : ZMod n) (x : Vec n) := (x i)^2
  have hp (i : ZMod n) : MeasurePreserving (fun x : Vec n ↦ x i) μ (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have hf (i : ZMod n) : MemLp (f i) 2 μ := gauss_sq_mem.comp_measurePreserving (hp i)
  have hi (i : ZMod n) : Integrable (f i) μ := (hf i).integrable (by norm_num)
  have hS : MemLp (fun x : Vec n ↦ ∑ i, f i x) 2 μ := by
    have E : (∑ i, f i) = (fun x ↦ ∑ i, f i x) := by
      funext x
      exact Finset.sum_apply _ _ _
    rw [← E]
    exact memLp_finsetSum' _ (fun i _ ↦ hf i)
  have hU : MemLp (radialVariance (n := n)) 2 μ := by
    have E : radialVariance (n := n) = fun x : Vec n ↦ (n:ℝ)⁻¹*(∑ i, f i x) := by
      funext x
      simp [radialVariance,f,div_eq_mul_inv,mul_comm]
    rw [E]
    exact hS.const_mul (n:ℝ)⁻¹
  have hMean : (∫ x, radialVariance x ∂μ) = 1 := by
    unfold radialVariance
    rw [integral_div]
    change (∫ x, ∑ i, f i x ∂μ)/n = _
    rw [integral_finset_sum _ (fun i _ ↦ hi i)]
    have H (i : ZMod n) : (∫ x, f i x ∂μ) = 1 := by
      change (∫ x, (fun y : ℝ ↦ y^2) (x i) ∂μ) = _
      have h := integral_map (μ := μ) (φ := fun x : Vec n ↦ x i)
        (hp i).measurable.aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ ↦ x^2) _ from (measurable_id.pow_const 2).aestronglyMeasurable)
      rw [(hp i).map_eq] at h
      exact h.symm.trans gauss_second
    simp only [H,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    exact div_self npos.ne'
  have hV : Var[fun x : ℝ ↦ x^2; gaussianReal 0 1] = 2 := by
    have H : Integrable (fun x : ℝ ↦ x^4) (gaussianReal 0 1) := by
      have E : (fun x : ℝ ↦ (x^2)^2) = fun x ↦ x^4 := by funext x; ring
      rw [← E]
      exact gauss_sq_mem.integrable_sq
    have hi := gauss_sq_mem.integrable (by norm_num)
    rw [variance_eq_integral (by fun_prop), gauss_second]
    have hForm : (fun x : ℝ ↦ (x^2-1)^2) = fun x ↦ x^4 - 2*x^2+1 := by funext x; ring
    rw [hForm,integral_add,integral_sub,integral_const_mul,gauss_second,gauss_fourth]
    · norm_num
    · exact H
    · exact hi.const_mul 2
    · exact H.sub (hi.const_mul 2)
    · exact integrable_const _
  have hVar : Var[radialVariance (n := n); μ] = 2/n := by
    have E : radialVariance (n := n) = fun x : Vec n ↦ (n:ℝ)⁻¹*(∑ i, f i x) := by
      funext x
      simp [radialVariance,f,div_eq_mul_inv,mul_comm]
    have Q : (∑ i : ZMod n, fun x : Vec n ↦ (x i)^2) = (fun x : Vec n ↦ ∑ i, f i x) := by
      funext x
      exact Finset.sum_apply _ _ _
    have P := variance_sum_pi (μ := fun _ : ZMod n ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x^2) (fun _ ↦ gauss_sq_mem)
    have hP : Var[(fun x : Vec n ↦ ∑ i, f i x); μ] =
        ∑ _i : ZMod n, Var[fun x : ℝ ↦ x^2; gaussianReal 0 1] := by
      rw [← Q]
      exact P
    rw [E,variance_const_mul,hP]
    simp only [hV,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    field_simp [npos.ne']
  refine ⟨hU.integrable (by norm_num),hMean,?_,?_⟩
  · exact (hU.sub (memLp_const (1:ℝ))).integrable_sq
  · have hM : Measurable (radialVariance (n := n)) := by
      unfold radialVariance
      exact Measurable.div_const (Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).pow_const 2)) _
    rwa [variance_eq_integral hM.aemeasurable,hMean] at hVar

private noncomputable def normalDensity (u x : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹ / Real.sqrt u * Real.exp (-x^2/(2*u))

private noncomputable def densityFirst (u x : ℝ) : ℝ :=
  normalDensity u x * ((x^2-u)/(2*u^2))

private noncomputable def densitySecond (u x : ℝ) : ℝ :=
  normalDensity u x * ((x^4-6*u*x^2+3*u^2)/(4*u^4))

private noncomputable def envelope (x : ℝ) : ℝ :=
  4*(x^4+12*x^2+12)*Real.exp (-(1/4)*x^2)

private theorem pdf_eq (u x : ℝ) (hu : 0<u) :
    normalDensity u x = gaussianPDFReal 0 u.toNNReal x := by
  simp only [normalDensity,gaussianPDFReal,Real.coe_toNNReal _ hu.le,sub_zero]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),div_eq_mul_inv,mul_inv_rev,
    mul_comm (Real.sqrt u)⁻¹]

private theorem pdf_integrable (u : ℝ) (hu : 0<u) : Integrable (normalDensity u) := by
  have H : normalDensity u = gaussianPDFReal 0 u.toNNReal := funext (fun x ↦ pdf_eq u x hu)
  rw [H]
  exact integrable_gaussianPDFReal _ _

private theorem pdf_deriv (u x : ℝ) (hu : 0<u) : HasDerivAt (fun t ↦ normalDensity t x) (densityFirst u x) u := by
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hS := Real.hasDerivAt_sqrt hu.ne'
  have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hP : HasDerivAt (fun t ↦ c / Real.sqrt t) (-c/(2*(Real.sqrt u)^3)) u := by
    have H := (hasDerivAt_const u c).div hS hs
    change HasDerivAt (fun t ↦ c / Real.sqrt t)
      ((0*Real.sqrt u - c*(1/(2*Real.sqrt u)))/(Real.sqrt u)^2) u at H
    convert H using 1
    field_simp [hs]
    ring
  have hu2 : 2*u ≠ 0 := by positivity
  have hE : HasDerivAt (fun t ↦ -x^2/(2*t)) (x^2/(2*u^2)) u := by
    have H := (hasDerivAt_const u (-x^2)).div ((hasDerivAt_id u).const_mul 2) hu2
    change HasDerivAt (fun t ↦ -x^2/(2*t)) ((0*(2*u)-(-x^2)*(2*1))/(2*u)^2) u at H
    convert H using 1
    field_simp [hu.ne']
    ring
  have H := hP.mul hE.exp
  change HasDerivAt (fun t ↦ normalDensity t x)
    (-c/(2*(Real.sqrt u)^3)*Real.exp (-x^2/(2*u)) +
      (c/Real.sqrt u)*(Real.exp (-x^2/(2*u))*(x^2/(2*u^2)))) u at H
  convert H using 1
  change (c/Real.sqrt u*Real.exp (-x^2/(2*u)))*((x^2-u)/(2*u^2)) = _
  rw [show (Real.sqrt u)^3 = Real.sqrt u*u by rw [pow_succ',Real.sq_sqrt hu.le]]
  field_simp [hu.ne',hs]
  ring

private theorem pdf_deriv2 (u x : ℝ) (hu : 0<u) : HasDerivAt (fun t ↦ densityFirst t x) (densitySecond u x) u := by
  have hD : 2*u^2 ≠ 0 := by positivity
  have hP : HasDerivAt (fun t ↦ (x^2-t)/(2*t^2)) ((u-2*x^2)/(2*u^3)) u := by
    have H := ((hasDerivAt_const u (x^2)).sub (hasDerivAt_id u)).div
      (((hasDerivAt_id u).pow 2).const_mul 2) hD
    change HasDerivAt (fun t ↦ (x^2-t)/(2*t^2))
      (((0-1)*(2*u^2)-(x^2-u)*(2*(2*u^(2-1)*1)))/(2*u^2)^2) u at H
    convert H using 1
    field_simp [hu.ne']
    ring
  have H := (pdf_deriv u x hu).mul hP
  change HasDerivAt (fun t ↦ densityFirst t x)
    (densityFirst u x*((x^2-u)/(2*u^2)) + normalDensity u x*((u-2*x^2)/(2*u^3))) u at H
  convert H using 1
  unfold densityFirst densitySecond
  field_simp [hu.ne']
  ring

private theorem envelope_integrable : Integrable envelope := by
  have h2 : Integrable (fun x : ℝ ↦ x^2*Real.exp (-(1/4)*x^2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (s := ((2:ℕ):ℝ)) (by norm_num : (0:ℝ)<1/4) (by norm_num))
  have h4 : Integrable (fun x : ℝ ↦ x^4*Real.exp (-(1/4)*x^2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (s := ((4:ℕ):ℝ)) (by norm_num : (0:ℝ)<1/4) (by norm_num))
  have h0 := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have he : envelope = fun x ↦ 4*(x^4*Real.exp (-(1/4)*x^2) +
      (12*(x^2*Real.exp (-(1/4)*x^2)) + 12*Real.exp (-(1/4)*x^2))) := by
    funext x
    unfold envelope
    ring
  rw [he]
  exact (h4.add ((h2.const_mul 12).add (h0.const_mul 12))).const_mul 4

private theorem pdf_bound (u x : ℝ) (hu : u ∈ Icc (1/2:ℝ) 2) :
    0 ≤ normalDensity u x ∧ normalDensity u x ≤ Real.exp (-(1/4)*x^2) := by
  have h0 : 0<u := by linarith [hu.1]
  refine ⟨by unfold normalDensity; positivity,?_⟩
  have H : (Real.sqrt (2*Real.pi))⁻¹ / Real.sqrt u ≤ 1 := by
    have HD : 1 ≤ Real.sqrt (2*Real.pi) *Real.sqrt u := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hh := mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ 2*Real.pi by positivity)
      linarith [Real.pi_gt_three]
    rw [div_eq_mul_inv, ← mul_inv_rev, mul_comm (Real.sqrt u)]
    exact inv_le_one_of_one_le₀ HD
  have E : -x^2/(2*u) ≤ -(1/4)*x^2 := by
    apply (div_le_iff₀ (by positivity : 0<2*u)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hu.2 (sq_nonneg x)]
  unfold normalDensity
  exact (mul_le_mul_of_nonneg_right H (Real.exp_nonneg _)).trans (by simpa using Real.exp_le_exp.mpr E)

private theorem pdf_bound₂ (u x : ℝ) (hu : u ∈ Icc (1/2:ℝ) 2) :
    |densitySecond u x| ≤ envelope x := by
  have h0 : 0<u := by linarith [hu.1]
  let P := x^4+12*x^2+12
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hBound : |x^4-6*u*x^2+3*u^2| ≤ P := by
    have h2 : u^2 ≤ 4 := by simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ h0.le hu.2 2
    have hUX := mul_le_mul_of_nonneg_right hu.2 (sq_nonneg x)
    have hUX0 : 0 ≤ u*x^2 := by positivity
    rw [abs_le]
    constructor <;> dsimp [P] <;> nlinarith
  have hRat : |x^4-6*u*x^2+3*u^2|/(4*u^4) ≤ 4*P := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hu.1 4
    have HP := mul_le_mul_of_nonneg_left H hP
    exact hBound.trans (by nlinarith)
  obtain ⟨hp0,hp⟩ := pdf_bound u x hu
  calc
    _ = normalDensity u x * (|x^4-6*u*x^2+3*u^2| / (4*u^4)) := by
      simp only [densitySecond,abs_mul,abs_div,abs_of_nonneg hp0,abs_of_nonneg (show 0 ≤ 4*u^4 by positivity)]
    _ ≤ Real.exp (-(1/4)*x^2)*(4*P) := mul_le_mul hp hRat (by positivity) (by positivity)
    _ = _ := by unfold envelope P; ring

private theorem pdf_bound₁ (x : ℝ) : |densityFirst 1 x| ≤ envelope x := by
  obtain ⟨hp0,hp⟩ := pdf_bound 1 x (by norm_num : (1:ℝ) ∈ Icc (1/2:ℝ) 2)
  have hP : |x^2-1|/2 ≤ 4*(x^4+12*x^2+12) := by
    have H : |x^2-1| ≤ x^2+1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    nlinarith [show 0 ≤ x^4 by positivity]
  calc
    _ = normalDensity 1 x * (|x^2-1|/2) := by simp [densityFirst,abs_mul,abs_div,abs_of_nonneg hp0]
    _ ≤ Real.exp (-(1/4)*x^2)*(4*(x^4+12*x^2+12)) := mul_le_mul hp hP (by positivity) (by positivity)
    _ = _ := by unfold envelope; ring

private theorem remainder_point (u x : ℝ) (hu : u ∈ Icc (1/2:ℝ) 2) :
    |normalDensity u x-normalDensity 1 x-(u-1)*densityFirst 1 x| ≤ envelope x*|u-1|^2 := by
  let G := Icc (1/2:ℝ) 2
  have hOne : (1:ℝ) ∈ G := by norm_num [G]
  have hDiff (w : ℝ) (hw : w∈G) :
      |densityFirst w x-densityFirst 1 x| ≤ envelope x*|w-1| := by
    have H := (convex_Icc (1/2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ densityFirst t x) (f' := fun t ↦ densitySecond t x)
      (fun t ht ↦ (pdf_deriv2 t x (by linarith [ht.1])).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using pdf_bound₂ t x ht) hOne hw
    simpa [Real.norm_eq_abs] using H
  let D := |u-1|
  let S := G ∩ Icc (1-D) (1+D)
  have hS : Convex ℝ S := (convex_Icc _ _).inter (convex_Icc _ _)
  have hO : (1:ℝ) ∈ S := ⟨hOne,by constructor <;> linarith [abs_nonneg (u-1)]⟩
  have hU : u ∈ S := by
    refine ⟨hu,?_⟩
    exact ⟨by linarith [(abs_le.mp (le_refl D)).1],by linarith [(abs_le.mp (le_refl D)).2]⟩
  let R (t : ℝ) := normalDensity t x-normalDensity 1 x-(t-1)*densityFirst 1 x
  have hDer (t : ℝ) (ht : t∈S) : HasDerivAt R (densityFirst t x-densityFirst 1 x) t := by
    have h0 : 0<t := by linarith [ht.1.1]
    have H := ((pdf_deriv t x h0).sub_const (normalDensity 1 x)).sub
      (((hasDerivAt_id t).sub_const 1).mul_const (densityFirst 1 x))
    change HasDerivAt R (densityFirst t x - 1*densityFirst 1 x) t at H
    simpa only [one_mul] using H
  have H := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := fun t ↦ densityFirst t x-densityFirst 1 x)
    (fun t ht ↦ (hDer t ht).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have HB : |t-1| ≤ D := abs_le.mpr ⟨by linarith [ht.2.1],by linarith [ht.2.2]⟩
      exact (hDiff t ht.1).trans (mul_le_mul_of_nonneg_left HB (by unfold envelope; positivity)))
    hO hU
  have hR : R 1 = 0 := by simp [R]
  rw [hR,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at H
  change |R u| ≤ envelope x*D^2
  calc
    _ ≤ (envelope x*D)*D := H
    _ = _ := by ring

private theorem prob_pdf (u : ℝ) (hu : 0<u) (A : Set ℝ) (hA : MeasurableSet A) :
    (gaussianReal 0 u.toNNReal).real A = ∫ x in A, normalDensity u x := by
  have H (x : ℝ) : gaussianPDFReal 0 u.toNNReal x • A.indicator (fun _ ↦ (1:ℝ)) x =
      A.indicator (normalDensity u) x := by
    by_cases h : x ∈ A <;> simp [h,Set.indicator,smul_eq_mul,pdf_eq u x hu]
  rw [← integral_indicator_one hA, integral_gaussianReal_eq_integral_smul
    ((Real.toNNReal_pos.mpr hu).ne')]
  change (∫ x, gaussianPDFReal 0 u.toNNReal x • A.indicator (fun _ ↦ (1:ℝ)) x) = _
  simp_rw [H]
  exact integral_indicator hA

private theorem envelope_nonneg (x : ℝ) : 0 ≤ envelope x := by unfold envelope; positivity

private theorem density_derivative_integrable : Integrable (densityFirst 1) := by
  apply envelope_integrable.mono' (by unfold densityFirst normalDensity; fun_prop)
  exact ae_of_all _ (fun x ↦ by simpa [Real.norm_eq_abs] using pdf_bound₁ x)

private theorem prob_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set ℝ) :
    0 ≤ μ.real A ∧ μ.real A ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ A)).trans_eq (by simp)⟩

private theorem gauss_taylor_event (u : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    |(gaussianReal 0 u.toNNReal).real A - (gaussianReal 0 1).real A -
      (u-1)*(∫ x in A, densityFirst 1 x)| ≤ (4+2*(∫ x, envelope x))* (u-1)^2 := by
  let C := ∫ x, envelope x
  have hC : 0 ≤ C := integral_nonneg_of_ae (ae_of_all _ envelope_nonneg)
  have hAint : (∫ x in A, envelope x) ≤ C :=
    setIntegral_le_integral envelope_integrable (ae_of_all _ envelope_nonneg)
  by_cases hu : u ∈ Icc (1/2:ℝ) 2
  · have hu0 : 0<u := by linarith [hu.1]
    have h1 := prob_pdf 1 (by norm_num) A hA
    rw [Real.toNNReal_one] at h1
    rw [prob_pdf u hu0 A hA,h1]
    have H : Integrable (fun x ↦ normalDensity u x-normalDensity 1 x) :=
      (pdf_integrable u hu0).sub (pdf_integrable 1 (by norm_num))
    have L := density_derivative_integrable.const_mul (u-1)
    rw [← integral_sub (pdf_integrable u hu0).integrableOn (pdf_integrable 1 (by norm_num)).integrableOn,
      ← integral_const_mul, ← integral_sub H.integrableOn L.integrableOn]
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x in A, ‖normalDensity u x-normalDensity 1 x-(u-1)*densityFirst 1 x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in A, envelope x *(u-1)^2 := by
        apply integral_mono (H.sub L).norm.integrableOn (envelope_integrable.mul_const _).integrableOn
        intro x
        change ‖normalDensity u x-normalDensity 1 x-(u-1)*densityFirst 1 x‖ ≤ envelope x*(u-1)^2
        rw [Real.norm_eq_abs,← sq_abs (u-1)]
        exact remainder_point u x hu
      _ = (∫ x in A, envelope x)*(u-1)^2 := integral_mul_const _ _
      _ ≤ C*(u-1)^2 := mul_le_mul_of_nonneg_right hAint (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by change C ≤ 4+2*C; linarith) (sq_nonneg _)
  · have hnot : 1/2 ≤ |u-1| := by
      have H : u < 1/2 ∨ 2 < u := by
        rcases lt_or_ge u (1/2) with H|H
        · exact Or.inl H
        · exact Or.inr (lt_of_not_ge (fun h ↦ hu ⟨H,h⟩))
      rcases H with h|h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have HD : |∫ x in A, densityFirst 1 x| ≤ C := by
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ∫ x in A, ‖densityFirst 1 x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in A, envelope x :=
          integral_mono density_derivative_integrable.norm.integrableOn envelope_integrable.integrableOn
            (fun x ↦ by simpa [Real.norm_eq_abs] using pdf_bound₁ x)
        _ ≤ _ := hAint
    have HP : |(gaussianReal 0 u.toNNReal).real A - (gaussianReal 0 1).real A| ≤ 1 := by
      have H1 := prob_le_one (gaussianReal 0 u.toNNReal) A
      have H2 := prob_le_one (gaussianReal 0 1) A
      rw [abs_le]
      constructor <;> linarith [H1.1,H1.2,H2.1,H2.2]
    have HD1 : 1 ≤ 4*|u-1|^2 := by nlinarith
    have HD2 : |u-1| ≤ 2*|u-1|^2 := by nlinarith [mul_nonneg (abs_nonneg (u-1)) (sub_nonneg.mpr hnot)]
    calc
      _ ≤ |(gaussianReal 0 u.toNNReal).real A - (gaussianReal 0 1).real A| +
          |(u-1)*(∫ x in A, densityFirst 1 x)| := by
            repeat' rw [← Real.norm_eq_abs]
            exact norm_sub_le _ _
      _ ≤ 1+|u-1| * C := by rw [abs_mul]; exact add_le_add HP (mul_le_mul_of_nonneg_left HD (abs_nonneg _))
      _ ≤ 4*|u-1|^2 + (2*|u-1|^2)*C := add_le_add HD1 (mul_le_mul_of_nonneg_right HD2 hC)
      _ = _ := by rw [sq_abs]; change _ = (4+2*C)*(u-1)^2; ring

private theorem convolution_meas (k : ZMod n) :
    Measurable (fun z : Vec n × Vec n ↦ cyclicConvolution z.1 z.2 k) := by
  unfold cyclicConvolution
  exact Measurable.div_const (Finset.measurable_sum _ (fun i _ ↦
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply (k-i)).comp measurable_snd))) _

private theorem event_cond (k : ZMod n) (A : Set ℝ) (hA : MeasurableSet A) :
    (coordinateLaw n k).real A =
      ∫ x : Vec n, (gaussianReal 0 (radialVariance x).toNNReal).real A ∂(standard n) := by
  letI : IsProbabilityMeasure (standard n) := by unfold standard; infer_instance
  let f (z : Vec n × Vec n) := cyclicConvolution z.1 z.2 k
  have hF : Measurable f := convolution_meas k
  rw [coordinateLaw,← integral_indicator_one hA]
  change (∫ x, A.indicator (fun _ ↦ (1:ℝ)) x ∂(((standard n).prod (standard n)).map f)) = _
  rw [integral_map hF.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable]
  have hInt : Integrable (fun z ↦ A.indicator (fun _ ↦ (1:ℝ)) (f z)) ((standard n).prod (standard n)) := by
    apply (integrable_const (1:ℝ)).mono' ((measurable_const.indicator hA).comp hF).aestronglyMeasurable
    exact ae_of_all _ (fun z ↦ by by_cases h : f z ∈ A <;> simp [Set.indicator,h])
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards with x
  have hM : Measurable (fun y ↦ f (x,y)) := hF.comp (measurable_const.prodMk measurable_id)
  rw [← integral_map hM.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,
    coordinate_given x k]
  exact integral_indicator_one hA

private theorem tv_bound :
    ∃ K : ℝ, 0<K ∧ ∀ (n : ℕ) [NeZero n] (k : ZMod n) (A : Set ℝ), MeasurableSet A →
      |(coordinateLaw n k).real A - (gaussianReal 0 1).real A| ≤ K/n := by
  let C := 4+2*(∫ x, envelope x)
  have hC : 0 < C := by
    have H : (0:ℝ) ≤ ∫ x, envelope x := integral_nonneg_of_ae (ae_of_all _ envelope_nonneg)
    dsimp [C]; linarith
  refine ⟨2*C,by positivity,?_⟩
  intro n _ k A hA
  letI : IsProbabilityMeasure (standard n) := by unfold standard; infer_instance
  let U := radialVariance (n := n)
  let μ := standard n
  let g (x : Vec n) := (gaussianReal 0 (U x).toNNReal).real A
  let p := (gaussianReal 0 1).real A
  let d := ∫ x in A, densityFirst 1 x
  have hUmeas : Measurable U := by
    dsimp [U,radialVariance]
    exact Measurable.div_const (Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).pow_const 2)) _
  have Hg : Measurable g := by
    dsimp [g]
    exact ((Measure.measurable_coe hA).comp
      (measurable_gaussianReal.comp (measurable_const.prodMk hUmeas.real_toNNReal))).ennreal_toReal
  have hg : Integrable g μ := (integrable_const (1:ℝ)).mono' Hg.aestronglyMeasurable
    (ae_of_all _ (fun x ↦ by
      have H := prob_le_one (gaussianReal 0 (U x).toNNReal) A
      simpa [g,Real.norm_eq_abs,abs_of_nonneg H.1] using H.2))
  obtain ⟨hU,hMean,hSq,hMoment⟩ := radial_moments n
  have hL : Integrable (fun x ↦ (U x-1)*d) μ := (hU.sub (integrable_const 1)).mul_const d
  have hI : Integrable (fun x ↦ g x-p-(U x-1)*d) μ := (hg.sub (integrable_const p)).sub hL
  have hGsub : Integrable (fun x ↦ g x-p) μ := hg.sub (integrable_const p)
  have hMeanR : (∫ x, g x-p-(U x-1)*d ∂μ) = (coordinateLaw n k).real A-p := by
    rw [integral_sub hGsub hL, integral_sub hg (integrable_const p),
      integral_mul_const, integral_sub hU (integrable_const (1:ℝ)), hMean,
      ← event_cond k A hA]
    simp
  rw [← hMeanR, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖g x-p-(U x-1)*d‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C*(U x-1)^2 ∂μ := by
      apply integral_mono hI.norm (hSq.const_mul C)
      intro x
      change ‖g x - p - (U x-1)*d‖ ≤ C*(U x-1)^2
      rw [Real.norm_eq_abs]
      exact gauss_taylor_event (U x) A hA
    _ = _ := by rw [integral_const_mul, hMoment]; ring

theorem OMA.solution : type_of% @OMA.S_mo_462932.main := by
  exact ⟨tv_bound,dc_distribution,product_char,char_gap⟩
