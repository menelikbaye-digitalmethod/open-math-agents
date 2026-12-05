import OMAStatements.S_mo_215903

open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_215903

private noncomputable def gaussian (A : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(A:ℂ)*(x:ℂ)^2)*Complex.cos (z*(x:ℂ))

private theorem gaussian_repr (A : ℝ) (z : ℂ) (x : ℝ) :
    gaussian A z x = (Complex.exp (-(A:ℂ)*(x:ℂ)^2+(Complex.I*z)*(x:ℂ)) +
      Complex.exp (-(A:ℂ)*(x:ℂ)^2+(-Complex.I*z)*(x:ℂ)))/2 := by
  unfold gaussian
  rw [Complex.cos, ← mul_div_assoc, mul_add]
  congr 2
  · rw [← Complex.exp_add]
    congr 1
    ring
  · rw [← Complex.exp_add]
    congr 1
    ring

private theorem gaussian_integrable {A : ℝ} (hA : 0 < A) (z : ℂ) : Integrable (gaussian A z) := by
  have hAn : (-(A:ℂ)).re < 0 := by simpa using neg_neg_of_pos hA
  have h₁ := integrable_cexp_quadratic' hAn (Complex.I*z) 0
  have h₂ := integrable_cexp_quadratic' hAn (-Complex.I*z) 0
  simp only [add_zero] at h₁ h₂
  convert (h₁.add h₂).div_const (2:ℂ) using 1
  exact funext (gaussian_repr A z)

private theorem gaussian_full {A : ℝ} (hA : 0 < A) (z : ℂ) :
    (∫ x : ℝ, gaussian A z x) = (Real.sqrt (Real.pi/A):ℂ) * Complex.exp (-z^2/(4*(A:ℂ))) := by
  have hAn : (-(A:ℂ)).re < 0 := by simpa using neg_neg_of_pos hA
  have h₁ := integrable_cexp_quadratic' hAn (Complex.I*z) 0
  have h₂ := integrable_cexp_quadratic' hAn (-Complex.I*z) 0
  simp only [add_zero] at h₁ h₂
  have hF (u : ℂ) : (∫ x : ℝ, Complex.exp (-(A:ℂ)*(x:ℂ)^2+u*(x:ℂ))) =
      (Real.sqrt (Real.pi/A):ℂ)*Complex.exp (-(u^2/(4*(-(A:ℂ))))) := by
    have H := integral_cexp_quadratic hAn u 0
    simp only [add_zero, neg_neg, zero_sub] at H
    have he : (((Real.pi : ℂ) / (A:ℂ)) ^ (1/2:ℂ)) = (Real.sqrt (Real.pi/A):ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), Complex.ofReal_div]
      norm_num
    rw [he] at H
    exact H
  simp_rw [gaussian_repr]
  rw [integral_div, integral_add h₁ h₂, hF, hF]
  have he : (Complex.I*z)^2 = -z^2 := by rw [mul_pow, Complex.I_sq]; ring
  have he' : (-Complex.I*z)^2 = -z^2 := by rw [neg_mul, neg_sq, he]
  rw [he, he']
  have hE : -(-z^2/(4*(-(A:ℂ)))) = -z^2/(4*(A:ℂ)) := by ring
  rw [hE]
  ring

private theorem gaussian_half {A : ℝ} (hA : 0 < A) (z : ℂ) :
    (∫ x in Ioi (0:ℝ), gaussian A z x) = (Real.sqrt (Real.pi/A):ℂ)/2 * Complex.exp (-z^2/(4*(A:ℂ))) := by
  have hf := gaussian_integrable hA z
  have he (x : ℝ) : gaussian A z (-x) = gaussian A z x := by
    unfold gaussian
    simp only [Complex.ofReal_neg, neg_sq, mul_neg, Complex.cos_neg]
  have hsame : (∫ x in Iic (0:ℝ), gaussian A z x) = ∫ x in Ioi (0:ℝ), gaussian A z x := by
    simpa only [neg_zero, he] using (integral_comp_neg_Ioi 0 (gaussian A z)).symm
  have h := gaussian_full hA z
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hf, compl_Ioi, hsame] at h
  linear_combination h/2


private noncomputable def heat (t x : ℝ) : ℝ := Real.exp (-x^2/(4*t))

private theorem heat_cos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∫ x in Ioi (0:ℝ), (heat t x:ℂ)*Complex.cos (z*(x:ℂ))) =
      (Real.sqrt Real.pi*Real.sqrt t:ℝ) * Complex.exp (-(t:ℂ)*z^2) := by
  have hA : 0 < 1/(4*t) := by positivity
  have H := gaussian_half hA z
  have hga (x : ℝ) : gaussian (1/(4*t)) z x = (heat t x:ℂ)*Complex.cos (z*(x:ℂ)) := by
    unfold gaussian heat
    rw [Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  simp_rw [hga] at H
  rw [H]
  have t0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpow : -z^2/(4*((1/(4*t):ℝ):ℂ)) = -(t:ℂ)*z^2 := by
    push_cast
    field_simp [t0]
  rw [hpow]
  suffices hs : Real.sqrt (Real.pi/(1/(4*t))) = 2*(Real.sqrt Real.pi*Real.sqrt t) by
    rw [hs]
    push_cast
    ring
  have hdiv : Real.pi/(1/(4*t)) = Real.pi*(4*t) := by field_simp [ht.ne']
  rw [hdiv, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

private theorem real_cos_mul_cosh (a b x : ℝ) :
    (Complex.cos (((a:ℂ)+Complex.I*(b:ℂ))*(x:ℂ))).re = Real.cos (a*x)*Real.cosh (b*x) := by
  rw [Complex.cos, Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.exp_re, Real.cosh_eq]
  simp [Complex.mul_re, Complex.mul_im, Real.cos_neg]
  ring

private theorem real_one_sub_cos_le (s : ℝ) : 1 - Real.cos s ≤ s^2/2 := by
  have he : s = 2*(s/2) := by ring
  conv_lhs => rw [he, Real.cos_two_mul']
  have hh := Real.sin_sq_le_sq (x := s/2)
  nlinarith [Real.sin_sq_add_cos_sq (s/2)]

private theorem cosh_le_exp_abs (s : ℝ) : Real.cosh s ≤ Real.exp |s| := by
  have hu : Real.exp s ≤ Real.exp |s| := Real.exp_le_exp.mpr (le_abs_self s)
  have hd : Real.exp (-s) ≤ Real.exp |s| := Real.exp_le_exp.mpr (neg_le_abs s)
  rw [Real.cosh_eq]
  linarith

private theorem one_sub_exp_neg_le (u : ℝ) : 1-Real.exp (-u) ≤ u := by
  have h := Real.add_one_le_exp (-u)
  linarith

private theorem cos_cosh_sub_one_bound (a b x : ℝ) :
    |Real.cos (a*x)*Real.cosh (b*x)-1| ≤
      ((a^2+b^2)/2)*x^2 * Real.exp ((b*x)^2/2) := by
  let S := (b*x)^2/2
  have hcos0 := sub_nonneg.mpr (Real.cos_le_one (a*x))
  have hcosh0 := sub_nonneg.mpr (Real.one_le_cosh (b*x))
  have hcosh := Real.cosh_le_exp_half_sq (b*x)
  have hu : Real.exp S - 1 ≤ S * Real.exp S := by
    have H := mul_le_mul_of_nonneg_right (one_sub_exp_neg_le S) (Real.exp_nonneg S)
    rwa [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at H
  have he : Real.cos (a*x)*Real.cosh (b*x)-1 =
      (Real.cosh (b*x)-1) - (1-Real.cos (a*x))*Real.cosh (b*x) := by ring
  rw [he]
  calc
    _ ≤ |Real.cosh (b*x)-1| + |(1-Real.cos (a*x))*Real.cosh (b*x)| := abs_sub _ _
    _ ≤ S * Real.exp S + ((a*x)^2/2)*Real.exp S := by
      rw [abs_of_nonneg hcosh0, abs_of_nonneg (mul_nonneg hcos0 (zero_le_one.trans (Real.one_le_cosh _)))]
      exact add_le_add ((sub_le_sub_right hcosh 1).trans hu)
        (mul_le_mul (real_one_sub_cos_le _) hcosh (zero_le_one.trans (Real.one_le_cosh _)) (by positivity))
    _ = _ := by dsimp [S]; ring


private noncomputable def schwingerBase (x t : ℝ) : ℝ := (t^2)⁻¹*heat t x

private theorem inverse_jacobian (q : ℝ) {t : ℝ} (ht : 0 < t) :
    (|(-1:ℝ)| * t^((-1:ℝ)-1)) • Real.exp ((-q)*(t^(-1:ℝ))) = (t^2)⁻¹*Real.exp (-q/t) := by
  rw [abs_neg, abs_one, one_mul, show (-1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num,
    Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_neg_one, smul_eq_mul, div_eq_mul_inv]

private theorem base_value {x : ℝ} (hx : 0 < x) :
    IntegrableOn (schwingerBase x) (Ioi (0:ℝ)) ∧ (∫ t in Ioi (0:ℝ), schwingerBase x t) = 4/x^2 := by
  let q := x^2/4
  have hq : 0 < q := by dsimp [q]; positivity
  let f := fun u : ℝ => Real.exp (-q*u)
  let g := fun t : ℝ => (|(-1:ℝ)| * t^((-1:ℝ)-1)) • f (t^(-1:ℝ))
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : g t = schwingerBase x t := by
    change (|(-1:ℝ)| * t^((-1:ℝ)-1)) • Real.exp (-q*t^(-1:ℝ)) = _
    rw [inverse_jacobian q ht]
    unfold schwingerBase heat
    congr 2
    dsimp [q]
    ring
  have hf : IntegrableOn f (Ioi (0:ℝ)) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) _
  refine ⟨((integrableOn_Ioi_comp_rpow_iff f (by norm_num : (-1:ℝ)≠0)).mpr hf).congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he]
  change (∫ t in Ioi (0:ℝ), (|(-1:ℝ)| * t^((-1:ℝ)-1)) • f (t^(-1:ℝ))) = _
  rw [integral_comp_rpow_Ioi f (by norm_num : (-1:ℝ)≠0)]
  unfold f
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hq), mul_zero, Real.exp_zero]
  dsimp [q]
  ring

private noncomputable def schwingerWeight (x t : ℝ) : ℝ := schwingerBase x t * Real.exp (-t)

private theorem schwinger_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (schwingerWeight x) (Ioi (0:ℝ)) := by
  apply (base_value hx).1.mono' (show Measurable (schwingerWeight x) from by
    unfold schwingerWeight schwingerBase heat
    fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [schwingerWeight, Real.norm_of_nonneg (by unfold schwingerBase heat; positivity)]
  exact mul_le_of_le_one_right (by unfold schwingerBase heat; positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le))

private theorem besselK_rep (x : ℝ) : besselK x = x/4*∫ t in Ioi (0:ℝ), schwingerWeight x t := by
  unfold besselK
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold schwingerWeight schwingerBase heat
  change (t^2)⁻¹ * Real.exp (-t-x^2/(4*t)) = _
  rw [sub_eq_add_neg, Real.exp_add]
  ring


private noncomputable def angularWave (a b x : ℝ) : ℝ := Real.cos (a*x)*Real.cosh (b*x)

private noncomputable def joint (a b t x : ℝ) : ℝ := schwingerBase x t * (Real.exp (-t)*angularWave a b x-1)

private theorem oscillation_le_exp {a b x : ℝ} (hb : |b| ≤ 1) (hx : 0 ≤ x) :
    |angularWave a b x| ≤ Real.exp x := by
  have hc : 0 ≤ Real.cosh (b*x) := zero_le_one.trans (Real.one_le_cosh _)
  unfold angularWave
  rw [abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ Real.cosh (b*x) := mul_le_of_le_one_left hc (Real.abs_cos_le_one _)
    _ ≤ Real.exp |b*x| := cosh_le_exp_abs _
    _ ≤ Real.exp x := Real.exp_le_exp.mpr (by rw [abs_mul, abs_of_nonneg hx]; exact mul_le_of_le_one_left hx hb)

private theorem oscillation_diff {a b x : ℝ} (hb : |b| ≤ 1) :
    |angularWave a b x-1| ≤ ((a^2+1)/2)*x^2*Real.exp (x^2/2) := by
  have hbs : b^2 ≤ 1 := by
    rw [← sq_abs b]
    simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
  apply (cos_cosh_sub_one_bound a b x).trans
  have hm : (b*x)^2 ≤ x^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hbs
  apply mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem joint_majorant_large {a b t x : ℝ} (hb : |b| ≤ 1) (ht : 0 < t) (hx : 0 ≤ x) :
    |joint a b t x| ≤ (t^2)⁻¹*(heat t (x-2*t)+heat t x) := by
  have hbase0 : 0 ≤ schwingerBase x t := by unfold schwingerBase heat; positivity
  have h : |Real.exp (-t)*angularWave a b x-1| ≤ Real.exp (-t+x)+1 := by
    calc
      _ ≤ |Real.exp (-t)*angularWave a b x| + |(1:ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_one, Real.exp_add]
        exact add_le_add (mul_le_mul_of_nonneg_left (oscillation_le_exp hb hx) (Real.exp_nonneg _)) le_rfl
  unfold joint
  rw [abs_mul, abs_of_nonneg hbase0]
  calc
    _ ≤ schwingerBase x t * (Real.exp (-t+x)+1) := mul_le_mul_of_nonneg_left h hbase0
    _ = _ := by
      have he : heat t x * Real.exp (-t+x) = heat t (x-2*t) := by
        unfold heat
        rw [← Real.exp_add]
        congr 1
        field_simp [ht.ne']
        ring
      unfold schwingerBase
      rw [mul_assoc, mul_add, he, mul_one]

private theorem joint_majorant_small {a b t x : ℝ} (hb : |b| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/4) :
    |joint a b t x| ≤ (t^2)⁻¹*(t*heat t x+((a^2+1)/2)*x^2*heat (2*t) x) := by
  have hbase0 : 0 ≤ schwingerBase x t := by unfold schwingerBase heat; positivity
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have he2 : |Real.exp (-t)-1| ≤ t := by rw [abs_of_nonpos (sub_nonpos.mpr he1), neg_sub]; exact one_sub_exp_neg_le t
  have h : |Real.exp (-t)*angularWave a b x-1| ≤ t+((a^2+1)/2)*x^2*Real.exp (x^2/2) := by
    rw [show Real.exp (-t)*angularWave a b x-1 = Real.exp (-t)*(angularWave a b x-1)+(Real.exp (-t)-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), add_comm]
    exact add_le_add he2 ((mul_le_of_le_one_left (abs_nonneg _) he1).trans (oscillation_diff hb))
  have he : heat t x * Real.exp (x^2/2) ≤ heat (2*t) x := by
    unfold heat
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H : (1:ℝ)/2 ≤ 1/(8*t) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hh : x^2/2 ≤ x^2/(8*t) := by
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left H (sq_nonneg x)
    have hh' : -x^2/(4*t)+x^2/2 ≤ -x^2/(8*t) := by
      have hid : x^2 / (4*t) = 2*(x^2/(8*t)) := by ring
      rw [neg_div, hid]
      exact (add_le_add (le_refl _) hh).trans_eq (by ring)
    convert hh' using 1
    ring
  unfold joint
  rw [abs_mul, abs_of_nonneg hbase0]
  apply (mul_le_mul_of_nonneg_left h hbase0).trans
  unfold schwingerBase
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ ((a^2+1)/2)*x^2 by positivity)
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left h2 (t*heat t x))
    (show 0 ≤ (t^2)⁻¹ by positivity)
  convert hh using 1 <;> ring


private theorem heat_integrable {t : ℝ} (ht : 0 < t) : Integrable (heat t) := by
  have h : 0 < 1/(4*t) := by positivity
  have he (x : ℝ) : -x^2/(4*t) = -(1/(4*t))*x^2 := by ring
  change Integrable (fun x : ℝ => Real.exp (-x^2/(4*t)))
  simp_rw [he]
  exact integrable_exp_neg_mul_sq h

private theorem heat_sqrt {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.pi/(1/(4*t))) = 2*(Real.sqrt Real.pi*Real.sqrt t) := by
  have hdiv : Real.pi/(1/(4*t)) = Real.pi*(4*t) := by field_simp [ht.ne']
  rw [hdiv, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

private theorem heat_mass {t : ℝ} (ht : 0 < t) : (∫ x in Ioi (0:ℝ), heat t x) = Real.sqrt Real.pi*Real.sqrt t := by
  have he (x : ℝ) : -x^2/(4*t) = -(1/(4*t))*x^2 := by ring
  simp only [heat, he, integral_gaussian_Ioi, heat_sqrt ht]
  ring

private theorem heat_add_mass {t : ℝ} (ht : 0 < t) (d : ℝ) :
    (∫ x : ℝ, heat t (x+d)) = 2*(Real.sqrt Real.pi*Real.sqrt t) := by
  rw [integral_add_right_eq_self]
  have he (x : ℝ) : -x^2/(4*t) = -(1/(4*t))*x^2 := by ring
  change (∫ x : ℝ, Real.exp (-x^2/(4*t))) = _
  simp_rw [he, integral_gaussian, heat_sqrt ht]

private theorem heat_add_integrable {t : ℝ} (ht : 0 < t) (d : ℝ) : Integrable (fun x => heat t (x+d)) := by
  by_contra hf
  have h := heat_add_mass ht d
  rw [integral_undef hf] at h
  have hp : 0 < 2*(Real.sqrt Real.pi*Real.sqrt t) := by positivity
  linarith

private noncomputable def moment : ℝ := ∫ x in Ioi (0:ℝ), x^2*heat 2 x

private theorem moment_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => x^2 * heat (2*t) x) (Ioi (0:ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2:ℝ)) (s := (2:ℝ))
    (b := 1/(8*t)) (by norm_num) (by norm_num) (by positivity)
  have he (x : ℝ) : -(1/(8*t))*x^2 = -x^2/(4*(2*t)) := by ring
  have hpow (x : ℝ) : x^(2:ℝ) = x^(2:ℕ) := Real.rpow_natCast x 2
  simp_rw [hpow, he] at h
  exact h

private theorem moment_value {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi (0:ℝ), x^2*heat (2*t) x) = t*Real.sqrt t*moment := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hrsq : r^2 = t := Real.sq_sqrt ht.le
  have H := integral_comp_mul_left_Ioi' (fun x : ℝ => x^2*heat (2*t) x) 0 hr
  simp only [smul_eq_mul, mul_zero] at H
  have he (x : ℝ) : (r*x)^2*heat (2*t) (r*x) = t*(x^2*heat 2 x) := by
    rw [mul_pow, hrsq]
    unfold heat
    have he : -(t*x^2)/(4*(2*t)) = -x^2/(4*2) := by field_simp [ht.ne']
    rw [mul_pow, hrsq, he]
    ring
  simp_rw [he, integral_const_mul] at H
  unfold moment
  rw [← H]
  ring

private theorem joint_section_integrable {a b t : ℝ} (hb : |b| ≤ 1) (ht : 0 < t) :
    IntegrableOn (joint a b t) (Ioi (0:ℝ)) := by
  have h₁ := (heat_add_integrable ht (-2*t)).integrableOn (s := Ioi (0:ℝ))
  have hm := (h₁.add (heat_integrable ht).integrableOn).const_mul ((t^2)⁻¹)
  apply hm.mono' (show Measurable (joint a b t) from by unfold joint schwingerBase heat angularWave; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖joint a b t x‖ ≤ (t^2)⁻¹*(heat t (x+-2*t)+heat t x)
  simpa only [Real.norm_eq_abs, sub_eq_add_neg, neg_mul] using
    (joint_majorant_large (a:=a) hb ht (show 0 < x from hx).le)

private theorem norm_section_large {a b t : ℝ} (hb : |b| ≤ 1) (ht : 0 < t) :
    (∫ x in Ioi (0:ℝ), ‖joint a b t x‖) ≤ 3*Real.sqrt Real.pi * t^(-3/2:ℝ) := by
  let h := fun x => heat t (x+(-2*t))
  have h₁ := heat_add_integrable ht (-2*t)
  have h₂ := (heat_integrable ht).integrableOn (s := Ioi (0:ℝ))
  have hm : IntegrableOn (fun x => (t^2)⁻¹*(h x+heat t x)) (Ioi (0:ℝ)) :=
    (h₁.integrableOn.add h₂).const_mul ((t^2)⁻¹)
  have H := setIntegral_mono_on (joint_section_integrable (a:=a) hb ht).norm hm measurableSet_Ioi
    (fun x hx => by
      simpa only [Real.norm_eq_abs, h, sub_eq_add_neg, neg_mul] using joint_majorant_large (a:=a) hb ht (show 0 < x from hx).le)
  rw [integral_const_mul, integral_add h₁.integrableOn h₂, heat_mass ht] at H
  have hle : (∫ x in Ioi (0:ℝ), h x) ≤ 2*(Real.sqrt Real.pi*Real.sqrt t) := by
    have ha := setIntegral_le_integral (s := Ioi (0:ℝ)) h₁ (Eventually.of_forall fun x => by unfold heat; positivity)
    rwa [heat_add_mass ht] at ha
  apply H.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (show 0 ≤ (t^2)⁻¹ by positivity)).trans_eq
  rw [show (-3/2:ℝ) = -(1+1/2) by norm_num, Real.rpow_neg ht.le, Real.rpow_add ht,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [ht.ne', (Real.sqrt_pos.2 ht).ne']
  nlinarith [Real.sq_sqrt ht.le]

private theorem norm_section_small {a b t : ℝ} (hb : |b| ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/4) :
    (∫ x in Ioi (0:ℝ), ‖joint a b t x‖) ≤
      (Real.sqrt Real.pi+((a^2+1)/2)*moment) * t^(-1/2:ℝ) := by
  have hg := (heat_integrable ht).integrableOn (s := Ioi (0:ℝ))
  have hm := moment_integrable ht
  have hM : IntegrableOn (fun x => (t^2)⁻¹*(t*heat t x+((a^2+1)/2)*(x^2*heat (2*t) x))) (Ioi (0:ℝ)) :=
    ((hg.const_mul t).add (hm.const_mul ((a^2+1)/2))).const_mul ((t^2)⁻¹)
  have H := setIntegral_mono_on (joint_section_integrable (a:=a) hb ht).norm hM measurableSet_Ioi (fun x _ => by
    simpa only [Real.norm_eq_abs, mul_assoc] using joint_majorant_small (a:=a) (x:=x) hb ht ht')
  rw [integral_const_mul, integral_add (hg.const_mul t) (hm.const_mul _), integral_const_mul, integral_const_mul,
    heat_mass ht, moment_value ht] at H
  apply H.trans_eq
  rw [show (-1/2:ℝ)=-(1/2) by norm_num, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  field_simp [ht.ne', (Real.sqrt_pos.2 ht).ne']
  rw [Real.sq_sqrt ht.le]

private noncomputable def gaussC (D : ℂ) (v : ℝ) : ℂ := Complex.exp (-D*(v:ℂ)^2)
private noncomputable def heatQuot (D : ℂ) (v : ℝ) : ℂ := (gaussC D v-1)/(v:ℂ)
private noncomputable def heatDefect (D : ℂ) (v : ℝ) : ℂ := (gaussC D v-1)/(v:ℂ)^2

private theorem gaussC_derivative (D : ℂ) (v : ℝ) : HasDerivAt (gaussC D) (-2*D*(v:ℂ)*gaussC D v) v := by
  have h := (((hasDerivAt_pow 2 (v:ℂ)).const_mul (-D)).cexp).comp_ofReal
  have he : Complex.exp (-D*(v:ℂ)^2)*(-D*((2:ℕ)*(v:ℂ)^(2-1))) =
      -2*D*(v:ℂ)*gaussC D v := by unfold gaussC; norm_num; ring
  rwa [he] at h

private theorem heatQuot_derivative (D : ℂ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (heatQuot D) (-2*D*gaussC D v - heatDefect D v) v := by
  have hvC : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hId : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 v := (hasDerivAt_id (v:ℂ)).comp_ofReal
  have h := ((gaussC_derivative D v).sub_const 1).div hId hvC
  have he : ((-2*D*(v:ℂ)*gaussC D v)*(v:ℂ) - (gaussC D v-1)*1)/(v:ℂ)^2 =
      -2*D*gaussC D v - heatDefect D v := by unfold heatDefect; field_simp [hvC]
  rwa [he] at h

private theorem heatQuot_continuous (D : ℂ) : ContinuousAt (heatQuot D) 0 := by
  have hd : HasDerivAt (gaussC D) 0 0 := by simpa using gaussC_derivative D 0
  have ht := hd.tendsto_slope
  apply continuousAt_iff_punctured_nhds.mpr
  have h0 : heatQuot D 0 = 0 := by simp [heatQuot]
  rw [h0]
  have he (v : ℝ) : slope (gaussC D) 0 v = heatQuot D v := by
    rw [slope, sub_zero, show gaussC D 0 = 1 by simp [gaussC], vsub_eq_sub]
    change ((v⁻¹:ℝ):ℂ) * (gaussC D v-1) = heatQuot D v
    rw [heatQuot, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  rwa [show slope (gaussC D) 0 = heatQuot D from funext he] at ht

private theorem norm_gaussC_le_one {D : ℂ} (hD : 0 < D.re) (v : ℝ) : ‖gaussC D v‖ ≤ 1 := by
  unfold gaussC
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  calc
    (-D*(v:ℂ)^2).re = -D.re*v^2 := by simp [pow_two, Complex.mul_re, Complex.mul_im]
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (sq_nonneg _)

private theorem heatQuot_atTop {D : ℂ} (hD : 0 < D.re) : Tendsto (heatQuot D) atTop (𝓝 0) := by
  have hb : ∀ᶠ v : ℝ in atTop, ‖heatQuot D v‖ ≤ 2/v := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    unfold heatQuot
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv.le]
    apply div_le_div_of_nonneg_right _ hv.le
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [norm_gaussC_le_one hD v]
  have hlim : Tendsto (fun v : ℝ => 2/v) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (2:ℝ)
  exact squeeze_zero_norm' hb hlim

private theorem heatDefect_integrable {D : ℂ} (hD : 0 < D.re) :
    IntegrableOn (heatDefect D) (Ioi (0:ℝ)) := by
  let r := (‖D‖+1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hMeas : Measurable (heatDefect D) := by unfold heatDefect gaussC; fun_prop
  have hinv : IntegrableOn (fun v : ℝ => (v^2)⁻¹) (Ioi r) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr).congr_fun _ measurableSet_Ioi
    intro v hv
    have hv0 : 0 < v := hr.trans hv
    change v ^ (-2:ℝ) = (v^2)⁻¹
    rw [Real.rpow_neg hv0.le, show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]
  have hlarge : IntegrableOn (heatDefect D) (Ioi r) := by
    apply (hinv.const_mul 2).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hr.trans hv
    change ‖(gaussC D v-1)/(v:ℂ)^2‖ ≤ 2*(v^2)⁻¹
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv0.le, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [norm_gaussC_le_one hD v]
  have hconst : IntegrableOn (fun _ : ℝ => 2*‖D‖) (Ioc 0 r) := (intervalIntegrable_const (c := 2*‖D‖)).1
  have hsmall : IntegrableOn (heatDefect D) (Ioc 0 r) := by
    apply hconst.mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' : 0 < v ∧ v ≤ r := hv
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg D])
    have hdv : ‖D‖*v ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left hv'.2 (norm_nonneg _)).trans
      dsimp [r]
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (by linarith)
    have hm : ‖-D*(v:ℂ)^2‖ ≤ 1 := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv'.1.le, pow_two, ← mul_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hv'.1.le) (hv'.2.trans hr1)).trans hdv
    change ‖(gaussC D v-1)/(v:ℂ)^2‖ ≤ 2*‖D‖
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv'.1.le]
    apply (div_le_iff₀ (pow_pos hv'.1 2)).2
    have H := Complex.norm_exp_sub_one_le hm
    simpa [gaussC, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv'.1.le, mul_assoc] using H
  have he : Ioc (0:ℝ) r ∪ Ioi r = Ioi 0 := by ext v; simp; constructor <;> (intro h; grind)
  rw [← he]
  exact hsmall.union hlarge

private theorem heatDefect_value {D : ℂ} (hD : 0 < D.re) :
    (∫ v in Ioi (0:ℝ), heatDefect D v) = -D * (Real.pi/D)^(1/2:ℂ) := by
  have hG : IntegrableOn (gaussC D) (Ioi (0:ℝ)) := (integrable_cexp_neg_mul_sq hD).integrableOn
  have hf := (hG.const_mul (-2*D)).sub (heatDefect_integrable hD)
  have H := integral_Ioi_of_hasDerivAt_of_tendsto (heatQuot_continuous D).continuousWithinAt
    (fun v hv => heatQuot_derivative D hv) hf (heatQuot_atTop hD)
  change (∫ v in Ioi (0:ℝ), (-2*D)*gaussC D v - heatDefect D v) = 0-heatQuot D 0 at H
  rw [integral_sub (hG.const_mul _) (heatDefect_integrable hD), integral_const_mul,
    show (∫ v in Ioi (0:ℝ), gaussC D v) = (Real.pi/D)^(1/2:ℂ)/2 from integral_gaussian_complex_Ioi hD] at H
  have h0 : heatQuot D 0 = 0 := by simp [heatQuot]
  rw [h0, sub_zero, sub_eq_zero] at H
  rw [← H]
  ring

private theorem sqrt_factor {D : ℂ} (hD : 0 < D.re) :
    D * (Real.pi/D)^(1/2:ℂ) = (Real.sqrt Real.pi:ℂ) * D^(1/2:ℂ) := by
  have hd0 : D ≠ 0 := by intro h; have hz := congrArg Complex.re h; simp at hz; linarith
  have hinv : D⁻¹ ≠ 0 := inv_ne_zero hd0
  have hp0 : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : D.arg ≠ Real.pi := fun h => (not_lt_of_ge hD.le) (Complex.arg_eq_pi_iff.1 h).1
  have hπ : ((Real.pi:ℂ)^(1/2:ℂ)) = (Real.sqrt Real.pi:ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]
    norm_num
  have hsep : (((Real.pi:ℂ)*D⁻¹)^(1/2:ℂ)) = ((Real.pi:ℂ)^(1/2:ℂ)) * (D⁻¹)^(1/2:ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hp0 hinv), Complex.log_ofReal_mul Real.pi_pos hinv,
      Complex.ofReal_log Real.pi_nonneg, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hp0,
      ← Complex.cpow_def_of_ne_zero hinv]
  have hhalf : D^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hd0
  have hsq : (D^(1/2:ℂ))^2 = D := by
    rw [pow_two, ← Complex.cpow_add _ _ hd0, show (1/2:ℂ)+1/2=1 by norm_num, Complex.cpow_one]
  rw [div_eq_mul_inv, hsep, hπ, Complex.inv_cpow _ _ harg]
  calc
    D*((Real.sqrt Real.pi:ℂ)*(D^(1/2:ℂ))⁻¹) =
        (D^(1/2:ℂ))^2*((Real.sqrt Real.pi:ℂ)*(D^(1/2:ℂ))⁻¹) := by rw [hsq]
    _ = _ := by field_simp [hhalf]


private noncomputable def weightedDefect (D : ℂ) (t : ℝ) : ℂ :=
  ((t^(-3/2:ℝ):ℝ):ℂ) * (Complex.exp (-D*(t:ℂ))-1)

private theorem weightedDefect_subst (D : ℂ) {v : ℝ} (hv : 0 < v) :
    (|(2:ℝ)| * v^((2:ℝ)-1)) • weightedDefect D (v^(2:ℝ)) = 2*heatDefect D v := by
  have hvC : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hs : v^(2:ℝ) = v^2 := Real.rpow_natCast v 2
  have hpow : (v^(2:ℝ))^(-3/2:ℝ) = (v^3)⁻¹ := by
    rw [← Real.rpow_mul hv.le, show (2:ℝ)*(-3/2) = -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg hv.le, Real.rpow_natCast]
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), show (2:ℝ)-1=1 by norm_num, Real.rpow_one,
    weightedDefect, hpow, hs]
  change ((2*v:ℝ):ℂ) * ((↑((v^3)⁻¹):ℂ) * (Complex.exp (-D*↑(v^2))-1)) = _
  unfold heatDefect gaussC
  push_cast
  field_simp [hvC]

private theorem weightedDefect_integral {D : ℂ} (hD : 0 < D.re) :
    IntegrableOn (weightedDefect D) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), weightedDefect D t) = -2*(Real.sqrt Real.pi:ℂ)*D^(1/2:ℂ) := by
  have hp : (2:ℝ) ≠ 0 := by norm_num
  have hi : IntegrableOn (fun v => (2:ℂ) * heatDefect D v) (Ioi (0:ℝ)) :=
    (heatDefect_integrable hD).const_mul (2:ℂ)
  have he (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) := weightedDefect_subst D hv
  refine ⟨(integrableOn_Ioi_comp_rpow_iff (weightedDefect D) hp).mp
    (hi.congr_fun (fun v hv => (he v hv).symm) measurableSet_Ioi), ?_⟩
  rw [← integral_comp_rpow_Ioi (weightedDefect D) hp, setIntegral_congr_fun measurableSet_Ioi he,
    integral_const_mul, heatDefect_value hD]
  calc
    _ = -2*(D*(Real.pi/D)^(1/2:ℂ)) := by ring
    _ = _ := by rw [sqrt_factor hD]; ring


private noncomputable abbrev posVolume : Measure ℝ := volume.restrict (Ioi (0:ℝ))

private noncomputable def timeBound (a t : ℝ) : ℝ :=
  if t ≤ 1/4 then (Real.sqrt Real.pi+((a^2+1)/2)*moment) * t^(-1/2:ℝ)
  else 3*Real.sqrt Real.pi*t^(-3/2:ℝ)

private theorem timeBound_integrable (a : ℝ) : IntegrableOn (timeBound a) (Ioi (0:ℝ)) := by
  have hS0 : IntegrableOn (fun t : ℝ => t^(-1/2:ℝ)) (Ioc 0 (1/4)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1/4) (by norm_num : (-1:ℝ) < -1/2)).1
  have hS : IntegrableOn (timeBound a) (Ioc 0 (1/4)) := by
    have h : IntegrableOn (fun t => (Real.sqrt Real.pi+((a^2+1)/2)*moment) * t^(-1/2:ℝ))
        (Ioc 0 (1/4)) := hS0.const_mul _
    apply h.congr_fun _ measurableSet_Ioc
    intro t ht
    exact (if_pos ht.2).symm
  have hL : IntegrableOn (timeBound a) (Ioi (1/4:ℝ)) := by
    have h : IntegrableOn (fun t => 3*Real.sqrt Real.pi*t^(-3/2:ℝ)) (Ioi (1/4:ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) (by norm_num : (0:ℝ) < 1/4)).const_mul _
    apply h.congr_fun _ measurableSet_Ioi
    intro t ht
    exact (if_neg (not_le_of_gt ht)).symm
  have he : Ioc (0:ℝ) (1/4) ∪ Ioi (1/4) = Ioi 0 := by ext t; simp
  rw [← he]
  exact hS.union hL

private theorem joint_time_bound {a b t : ℝ} (hb : |b| ≤ 1) (ht : 0 < t) :
    (∫ x, ‖joint a b t x‖ ∂posVolume) ≤ timeBound a t := by
  by_cases h : t ≤ 1/4
  · rw [timeBound, if_pos h]
    exact norm_section_small hb ht h
  · rw [timeBound, if_neg h]
    exact norm_section_large hb ht

private theorem joint_measurable (a b : ℝ) : Measurable (fun p : ℝ × ℝ => joint a b p.1 p.2) := by
  unfold joint schwingerBase heat angularWave
  fun_prop

private theorem joint_prod_integrable {a b : ℝ} (hb : |b| ≤ 1) :
    Integrable (fun p : ℝ × ℝ => joint a b p.1 p.2) (posVolume.prod posVolume) := by
  have hM := (joint_measurable a b).aestronglyMeasurable (μ:=posVolume.prod posVolume)
  apply (integrable_prod_iff hM).2
  refine ⟨?_, ?_⟩
  · change ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), IntegrableOn (joint a b t) (Ioi (0:ℝ))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact joint_section_integrable hb ht
  · have hm := (joint_measurable a b).norm.stronglyMeasurable.integral_prod_right' (ν:=posVolume)
    apply (timeBound_integrable a).mono' (μ:=posVolume) hm.aestronglyMeasurable
    change ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖∫ x, ‖joint a b t x‖ ∂posVolume‖ ≤ timeBound a t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact joint_time_bound hb ht

private theorem waveHeat_integrable (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => heat t x * angularWave a b x) (Ioi (0:ℝ)) := by
  let z := (a:ℂ)+Complex.I*(b:ℂ)
  have he (x : ℝ) : gaussian (1/(4*t)) z x = (heat t x:ℂ)*Complex.cos (z*(x:ℂ)) := by
    unfold gaussian heat
    rw [Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  have h := (gaussian_integrable (by positivity : 0 < 1/(4*t)) z).integrableOn (s:=Ioi (0:ℝ))
  have hr : IntegrableOn (fun x => (gaussian (1/(4*t)) z x).re) (Ioi (0:ℝ)) :=
    Complex.reCLM.integrable_comp h
  apply hr.congr_fun _ measurableSet_Ioi
  intro x _
  change (gaussian (1/(4*t)) z x).re = _
  rw [he]
  simp [Complex.mul_re, z, real_cos_mul_cosh, angularWave]

private theorem waveHeat_value (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi (0:ℝ), heat t x*angularWave a b x) =
      (Real.sqrt Real.pi*Real.sqrt t)*(Complex.exp (-(t:ℂ)*((a:ℂ)+Complex.I*(b:ℂ))^2)).re := by
  let z := (a:ℂ)+Complex.I*(b:ℂ)
  have he (x : ℝ) : gaussian (1/(4*t)) z x = (heat t x:ℂ)*Complex.cos (z*(x:ℂ)) := by
    unfold gaussian heat
    rw [Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  have hF : IntegrableOn (fun x => (heat t x:ℂ)*Complex.cos (z*(x:ℂ))) (Ioi (0:ℝ)) := by
    rw [← show gaussian (1/(4*t)) z = (fun x => (heat t x:ℂ)*Complex.cos (z*(x:ℂ))) from funext he]
    exact (gaussian_integrable (by positivity : 0 < 1/(4*t)) z).integrableOn
  have H := congrArg Complex.re (heat_cos ht z)
  have h := integral_re hF
  change (∫ x in Ioi (0:ℝ), ((heat t x:ℂ)*Complex.cos (z*(x:ℂ))).re) =
    (∫ x in Ioi (0:ℝ), (heat t x:ℂ)*Complex.cos (z*(x:ℂ))).re at h
  rw [← h] at H
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, real_cos_mul_cosh,
    angularWave, z] using H

private theorem joint_section_value (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, joint a b t x ∂posVolume) = Real.sqrt Real.pi*
      (weightedDefect (1+((a:ℂ)+Complex.I*(b:ℂ))^2) t).re := by
  let z := (a:ℂ)+Complex.I*(b:ℂ)
  have hf (x : ℝ) : joint a b t x = (t^2)⁻¹*(Real.exp (-t)*(heat t x*angularWave a b x)-heat t x) := by
    unfold joint schwingerBase
    ring
  change (∫ x in Ioi (0:ℝ), joint a b t x) = _
  simp_rw [hf, integral_const_mul]
  rw [integral_sub ((waveHeat_integrable a b ht).const_mul _) (heat_integrable ht).integrableOn,
    integral_const_mul, waveHeat_value a b ht, heat_mass ht]
  have hpow : (t^2)⁻¹*Real.sqrt t = t^(-3/2:ℝ) := by
    rw [show (-3/2:ℝ) = -(1+1/2) by norm_num, Real.rpow_neg ht.le, Real.rpow_add ht,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [ht.ne', (Real.sqrt_pos.2 ht).ne']
    nlinarith [Real.sq_sqrt ht.le]
  have he : Complex.exp (-(1+z^2)*(t:ℂ)) = (Real.exp (-t):ℂ)*Complex.exp (-(t:ℂ)*z^2) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    ring
  unfold weightedDefect
  rw [show ((a:ℂ)+Complex.I*(b:ℂ))=z by rfl, he]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have H := hpow
  linear_combination H*Real.sqrt Real.pi*(Real.exp (-t)*(Complex.exp (-(t:ℂ)*z^2)).re-1)

private theorem radicand_re_positive {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ 1) :
    0 < (1+((a:ℂ)+Complex.I*(b:ℂ))^2).re := by
  have hs : b^2 ≤ 1 := by rw [← sq_abs b]; simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    zero_mul, mul_zero, sub_zero, zero_add, add_zero, one_mul]
  nlinarith [sq_pos_of_pos ha]

private theorem joint_integral_value {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ 1) :
    (∫ t, ∫ x, joint a b t x ∂posVolume ∂posVolume) =
      -2*Real.pi*(((1+((a:ℂ)+Complex.I*(b:ℂ))^2):ℂ)^(1/2:ℂ)).re := by
  let D := (1+((a:ℂ)+Complex.I*(b:ℂ))^2)
  have hD : 0 < D.re := radicand_re_positive ha hb
  change (∫ t in Ioi (0:ℝ), ∫ x, joint a b t x ∂posVolume) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => joint_section_value a b ht), integral_const_mul]
  have H := weightedDefect_integral hD
  have h := integral_re H.1
  change (∫ t in Ioi (0:ℝ), (weightedDefect D t).re) = (∫ t in Ioi (0:ℝ), weightedDefect D t).re at h
  change Real.sqrt Real.pi * (∫ t in Ioi (0:ℝ), (weightedDefect D t).re) = -2*Real.pi*(D^(1/2:ℂ)).re
  rw [h, H.2]
  simp [Complex.mul_re, Complex.mul_im]
  ring_nf
  rw [Real.sq_sqrt Real.pi_nonneg]
  ring


private noncomputable def fixedDefect (a b x : ℝ) : ℝ :=
  angularWave a b x*besselK x/x - (x^2)⁻¹

private theorem fixed_defect_rep (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    fixedDefect a b x = (1/4)*∫ t, joint a b t x ∂posVolume := by
  have hw := schwinger_integrable hx
  have hbase := base_value hx
  have he (t : ℝ) : joint a b t x = angularWave a b x * schwingerWeight x t - schwingerBase x t := by
    unfold joint schwingerWeight
    ring
  unfold fixedDefect
  rw [besselK_rep x]
  change angularWave a b x * (x/4 * ∫ t in Ioi (0:ℝ), schwingerWeight x t)/x - (x^2)⁻¹ =
    (1/4)* ∫ t in Ioi (0:ℝ), joint a b t x
  simp_rw [he]
  rw [integral_sub (hw.const_mul _) hbase.1, integral_const_mul, hbase.2]
  field_simp [hx.ne']

private theorem fixed_defect_integrable {a b : ℝ} (hb : |b| ≤ 1) :
    IntegrableOn (fixedDefect a b) (Ioi (0:ℝ)) := by
  have hP := joint_prod_integrable (a:=a) hb
  have h : IntegrableOn (fun x => (1/4)*∫ t, joint a b t x ∂posVolume) (Ioi (0:ℝ)) :=
    hP.integral_prod_right.const_mul _
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  exact (fixed_defect_rep a b hx).symm

private theorem fixed_defect_value {a b : ℝ} (ha : 0 < a) (hb : |b| ≤ 1) :
    (∫ x, fixedDefect a b x ∂posVolume) = -(Real.pi/2)*(((1+((a:ℂ)+Complex.I*(b:ℂ))^2):ℂ)^(1/2:ℂ)).re := by
  change (∫ x in Ioi (0:ℝ), fixedDefect a b x) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => fixed_defect_rep a b hx), integral_const_mul]
  change (1/4)*(∫ x, ∫ t, joint a b t x ∂posVolume ∂posVolume) = _
  rw [← integral_integral_swap (joint_prod_integrable (a:=a) hb), joint_integral_value ha hb]
  ring

private noncomputable def massiveBound (a : ℝ) : ℝ := (1/4)*∫ t, timeBound a t ∂posVolume

private theorem fixed_defect_norm {a b : ℝ} (hb : |b| ≤ 1) :
    (∫ x, ‖fixedDefect a b x‖ ∂posVolume) ≤ massiveBound a := by
  have hP := joint_prod_integrable (a:=a) hb
  have hf : IntegrableOn (fun x => (1/4)*∫ t, ‖joint a b t x‖ ∂posVolume) (Ioi (0:ℝ)) :=
    hP.norm.integral_prod_right.const_mul _
  change (∫ x in Ioi (0:ℝ), ‖fixedDefect a b x‖) ≤ _
  have he := setIntegral_mono_on (fixed_defect_integrable (a:=a) hb).norm hf measurableSet_Ioi (fun x hx => by
    simp only [fixed_defect_rep a b hx, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num))
  rw [integral_const_mul] at he
  apply he.trans
  change (1/4)*(∫ x, ∫ t, ‖joint a b t x‖ ∂posVolume ∂posVolume) ≤ _
  rw [← integral_integral_swap hP.norm, massiveBound]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact setIntegral_mono_on hP.norm.integral_prod_left (timeBound_integrable a) measurableSet_Ioi
    (fun t ht => joint_time_bound hb ht)


private noncomputable def regularized (a b c x : ℝ) : ℝ := original a b c x - (c*x^2)⁻¹
private noncomputable abbrev angleVolume : Measure ℝ := volume.restrict (Ioc (0:ℝ) Real.pi)

private theorem angle_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (θ : ℝ) : |b*Real.cos θ| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hb]
  exact (mul_le_of_le_one_right hb (Real.abs_cos_le_one _)).trans hb'

private theorem besselK_measurable : Measurable besselK := by
  have hM : Measurable (fun p : ℝ × ℝ => (p.2^2)⁻¹ * Real.exp (-p.2-p.1^2/(4*p.2))) := by fun_prop
  have h := hM.stronglyMeasurable.integral_prod_right' (ν:=posVolume)
  unfold besselK
  exact (measurable_id.div_const 4).mul h.measurable

private theorem fixedAngle_measurable (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ => fixedDefect a (b*Real.cos p.1) p.2) := by
  have hK := besselK_measurable.comp (measurable_snd : Measurable fun p : ℝ×ℝ => p.2)
  unfold fixedDefect angularWave
  exact ((((Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)).mul
      (Real.continuous_cosh.measurable.comp ((measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst)).mul measurable_snd))).mul
    hK).div measurable_snd).sub ((measurable_snd.pow_const 2).inv)

private theorem angle_prod_integrable {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Integrable (fun p : ℝ × ℝ => fixedDefect a (b*Real.cos p.1) p.2) (Measure.prod angleVolume posVolume) := by
  let F : ℝ × ℝ → ℝ := fun p => fixedDefect a (b*Real.cos p.1) p.2
  have hM : Measurable F := fixedAngle_measurable a b
  have hf : AEStronglyMeasurable F (Measure.prod angleVolume posVolume) := hM.aestronglyMeasurable
  change Integrable F (Measure.prod angleVolume posVolume)
  apply (integrable_prod_iff (μ:=angleVolume) (ν:=posVolume) hf).2
  constructor
  · apply Eventually.of_forall
    intro θ
    change IntegrableOn (fixedDefect a (b*Real.cos θ)) (Ioi (0:ℝ))
    exact fixed_defect_integrable (a:=a) (angle_bound hb hb' θ)
  · have hconst : IntegrableOn (fun _ : ℝ => massiveBound a) (Ioc 0 Real.pi) :=
      (intervalIntegrable_const (c:=massiveBound a)).1
    have hm := hM.norm.stronglyMeasurable.integral_prod_right' (ν:=posVolume)
    apply hconst.mono' hm.aestronglyMeasurable
    filter_upwards with θ
    change ‖∫ x, ‖fixedDefect a (b*Real.cos θ) x‖ ∂posVolume‖ ≤ massiveBound a
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact fixed_defect_norm (a:=a) (b:=b*Real.cos θ) (angle_bound hb hb' θ)

private theorem angle_average (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    regularized a b 1 x = Real.pi⁻¹*∫ θ, fixedDefect a (b*Real.cos θ) x ∂angleVolume := by
  have hC : Continuous (fun θ => Real.cosh ((b*x)*Real.cos θ)) := by fun_prop
  let A := Real.cos (a*x)*besselK x/x
  have he (θ : ℝ) : fixedDefect a (b*Real.cos θ) x = A*Real.cosh ((b*x)*Real.cos θ)-(x^2)⁻¹ := by
    unfold fixedDefect angularWave
    rw [show (b*Real.cos θ)*x = (b*x)*Real.cos θ by ring]
    dsimp [A]
    ring
  change regularized a b 1 x = Real.pi⁻¹*∫ θ in Ioc (0:ℝ) Real.pi, fixedDefect a (b*Real.cos θ) x
  rw [← intervalIntegral.integral_of_le Real.pi_nonneg]
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hC.const_mul A).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold regularized original besselI
  simp only [one_mul]
  dsimp [A]
  field_simp [Real.pi_ne_zero, hx.ne']

private theorem normalized_integral {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    IntegrableOn (regularized a b 1) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), regularized a b 1 x) = finitePart a b 1 := by
  have hP := angle_prod_integrable (a:=a) hb hb'
  have h : IntegrableOn (fun x => Real.pi⁻¹*∫ θ, fixedDefect a (b*Real.cos θ) x ∂angleVolume) (Ioi (0:ℝ)) :=
    hP.integral_prod_right.const_mul _
  refine ⟨h.congr_fun (fun x hx => (angle_average a b hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => angle_average a b hx), integral_const_mul]
  change Real.pi⁻¹*(∫ x, ∫ θ, fixedDefect a (b*Real.cos θ) x ∂angleVolume ∂posVolume) = _
  rw [← integral_integral_swap hP]
  change Real.pi⁻¹*(∫ θ in Ioc (0:ℝ) Real.pi, ∫ x, fixedDefect a (b*Real.cos θ) x ∂posVolume) = _
  rw [setIntegral_congr_fun measurableSet_Ioc (fun θ _ => fixed_defect_value ha (angle_bound hb hb' θ)),
    integral_const_mul]
  unfold finitePart
  simp only [div_one, intervalIntegral.integral_of_le Real.pi_nonneg]
  field_simp [Real.pi_ne_zero]

private theorem rescale {a b c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    regularized a b c x = c*regularized (a/c) (b/c) 1 (c*x) := by
  have ha : a/c*(c*x) = a*x := by field_simp [hc.ne']
  have hb : b/c*(c*x) = b*x := by field_simp [hc.ne']
  unfold regularized original
  rw [ha,hb]
  simp only [one_mul]
  field_simp [hc.ne', hx.ne']

private theorem regularized_integral {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hbc : b ≤ c) :
    IntegrableOn (regularized a b c) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), regularized a b c x) = finitePart a b c := by
  have hn := normalized_integral (div_pos ha hc) (div_nonneg hb hc.le) ((div_le_one hc).2 hbc)
  have hf : IntegrableOn (fun x => regularized (a/c) (b/c) 1 (c*x)) (Ioi (0:ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff _ 0 hc).mpr (by simpa only [mul_zero] using hn.1)
  have hh : IntegrableOn (fun x => c*regularized (a/c) (b/c) 1 (c*x)) (Ioi (0:ℝ)) := hf.const_mul _
  refine ⟨hh.congr_fun (fun x hx => (rescale hc hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => rescale hc hx), integral_const_mul]
  have H := integral_comp_mul_left_Ioi' (regularized (a/c) (b/c) 1) 0 hc
  simpa only [smul_eq_mul, mul_zero, hn.2, finitePart, div_one] using H


private theorem cutoff_integral_tendsto {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0:ℝ))) :
    Tendsto (fun ε => ∫ x in Ioi ε, f x) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0:ℝ), f x)) := by
  have ha : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (aecover_Ioi_of_Ioi (μ:=volume) ha).integral_tendsto_of_countably_generated hf
  apply Tendsto.congr' _ h
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  change (∫ x, f x ∂((volume.restrict (Ioi (0:ℝ))).restrict (Ioi ε))) = ∫ x in Ioi ε, f x
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi he.le)]

private theorem leading_integral {c ε : ℝ} (_hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => (c*x^2)⁻¹) (Ioi ε) ∧
      (∫ x in Ioi ε, (c*x^2)⁻¹) = 1/(c*ε) := by
  have he (x : ℝ) (hx : x ∈ Ioi ε) : c⁻¹*x^(-2:ℝ) = (c*x^2)⁻¹ := by
    have hx0 : 0 < x := hε.trans hx
    rw [Real.rpow_neg hx0.le, show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast, mul_inv, mul_comm]
  have hi : IntegrableOn (fun x : ℝ => c⁻¹*x^(-2:ℝ)) (Ioi ε) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hε).const_mul _
  refine ⟨hi.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hε]
  norm_num [Real.rpow_neg_one, one_div, mul_inv, mul_comm]

private theorem cutoff_eq {a b c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hi : IntegrableOn (regularized a b c) (Ioi (0:ℝ))) :
    IntegrableOn (original a b c) (Ioi ε) ∧
      cutoff a b c ε - 1/(c*ε) = ∫ x in Ioi ε, regularized a b c x := by
  have hr := hi.mono_set (Ioi_subset_Ioi hε.le)
  obtain ⟨hl, hv⟩ := leading_integral hc hε
  have h : IntegrableOn (fun x => regularized a b c x + (c*x^2)⁻¹) (Ioi ε) := hr.add hl
  have ho : IntegrableOn (original a b c) (Ioi ε) := h.congr_fun
    (fun x _ => sub_add_cancel _ _) measurableSet_Ioi
  refine ⟨ho, ?_⟩
  change (∫ x in Ioi ε, original a b c x) - 1/(c*ε) = _
  rw [← hv, ← integral_sub ho hl]
  rfl

private theorem convergent_range {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≤ c) :
    (∀ ε > 0, IntegrableOn (original a b c) (Ioi ε)) ∧
    Tendsto (fun ε => cutoff a b c ε - 1/(c*ε)) (𝓝[>] 0) (𝓝 (finitePart a b c)) := by
  obtain ⟨hi, hv⟩ := regularized_integral ha hb.le hc hbc
  refine ⟨fun _ hε => (cutoff_eq hc hε hi).1, ?_⟩
  have H := cutoff_integral_tendsto hi
  rw [hv] at H
  apply Tendsto.congr' _ H
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cutoff_eq hc hε hi).2.symm


private theorem k_nonnegative_upper {s : ℝ} (hs : 0 < s) : 0 ≤ besselK s ∧ besselK s ≤ s⁻¹ := by
  have hw : ∀ t : ℝ, 0 ≤ schwingerWeight s t := by intro t; unfold schwingerWeight schwingerBase heat; positivity
  have hu := setIntegral_mono_on (schwinger_integrable hs) (base_value hs).1 measurableSet_Ioi (fun t ht => by
    have ht' : 0 < t := ht
    unfold schwingerWeight
    exact mul_le_of_le_one_right (by unfold schwingerBase heat; positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht'.le)))
  rw [(base_value hs).2] at hu
  rw [besselK_rep]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg hw), ?_⟩
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by field_simp [hs.ne'])

private theorem k_lower {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    δ/(2*(1+δ)^2)*Real.exp (-(1+δ/2)*s) ≤ besselK s := by
  let d := s/2
  let e := d*(1+δ)
  let C := (e^2)⁻¹*Real.exp (-(1+δ/2)*s)
  have hd : 0 < d := by dsimp [d]; positivity
  have hde : d ≤ e := by dsimp [e]; nlinarith [mul_nonneg hd.le hδ.le]
  have hSubs : Ioc d e ⊆ Ioi (0:ℝ) := fun _ h => hd.trans h.1
  have hw : IntegrableOn (schwingerWeight s) (Ioc d e) := (schwinger_integrable hs).mono_set hSubs
  have hf (t : ℝ) (ht : t ∈ Ioc d e) : C ≤ schwingerWeight s t := by
    have ht0 : 0 < t := hSubs ht
    have hpow : (e^2)⁻¹ ≤ (t^2)⁻¹ := inv_anti₀ (pow_pos ht0 _) (pow_le_pow_left₀ ht0.le ht.2 _)
    have hfrac : s^2/(4*t) ≤ d := by
      apply (div_le_iff₀ (by positivity)).2
      have H := mul_le_mul_of_nonneg_left ht.1.le hd.le
      dsimp [d] at H ⊢
      nlinarith
    have he : -(1+δ/2)*s ≤ -t-s^2/(4*t) := by
      have ht' := ht.2
      dsimp [e,d] at ht' hfrac
      linarith
    have hval : schwingerWeight s t = (t^2)⁻¹*Real.exp (-t-s^2/(4*t)) := by
      unfold schwingerWeight schwingerBase heat
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hval]
    exact mul_le_mul hpow (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
  have hconst : IntegrableOn (fun _ : ℝ => C) (Ioc d e) := (intervalIntegrable_const (c:=C)).1
  have h' := setIntegral_mono_on hconst hw measurableSet_Ioc hf
  have hw0 : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] schwingerWeight s := Eventually.of_forall (fun t => by
    unfold schwingerWeight schwingerBase heat; positivity)
  have hm := setIntegral_mono_set (schwinger_integrable hs) hw0 (Eventually.of_forall hSubs)
  have hC : (∫ _ : ℝ in Ioc d e, C) = (e-d)*C := by
    rw [← intervalIntegral.integral_of_le hde, intervalIntegral.integral_const, smul_eq_mul]
  rw [hC] at h'
  rw [besselK_rep]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h'.trans hm) (by positivity))
  dsimp [C,e,d]
  have hδ' : 1+δ ≠ 0 := by positivity
  field_simp [hs.ne', hδ']
  ring_nf
  exact le_rfl

private theorem i_nonnegative_upper {s : ℝ} (hs : 0 ≤ s) : 0 ≤ besselI s ∧ besselI s ≤ Real.exp s := by
  have hC : IntervalIntegrable (fun θ => Real.cosh (s*Real.cos θ)) volume 0 Real.pi :=
    (show Continuous (fun θ => Real.cosh (s*Real.cos θ)) by fun_prop).intervalIntegrable _ _
  have h₀ : 0 ≤ ∫ θ in (0:ℝ)..Real.pi, Real.cosh (s*Real.cos θ) :=
    intervalIntegral.integral_nonneg Real.pi_nonneg (fun θ _ => zero_le_one.trans (Real.one_le_cosh _))
  have hu := intervalIntegral.integral_mono_on Real.pi_nonneg hC intervalIntegrable_const (fun θ _ => by
    apply (cosh_le_exp_abs _).trans
    apply Real.exp_le_exp.mpr
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs (Real.abs_cos_le_one _))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu
  unfold besselI
  exact ⟨div_nonneg h₀ Real.pi_nonneg, (div_le_iff₀ Real.pi_pos).2 (by simpa only [mul_comm] using hu)⟩

private theorem i_lower {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (δ/(2*Real.pi))*Real.exp ((1-δ^2/2)*s) ≤ besselI s := by
  have hC : Continuous (fun θ => Real.cosh (s*Real.cos θ)) := by fun_prop
  have hpoint (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) δ) :
      (1/2)*Real.exp ((1-δ^2/2)*s) ≤ Real.cosh (s*Real.cos θ) := by
    have hc : 1-δ^2/2 ≤ Real.cos θ := by
      have hp := pow_le_pow_left₀ hθ.1 hθ.2 2
      linarith [real_one_sub_cos_le θ]
    calc
      _ ≤ (1/2)*Real.exp (s*Real.cos θ) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        calc
          (1-δ^2/2)*s ≤ Real.cos θ*s := mul_le_mul_of_nonneg_right hc hs
          _ = s*Real.cos θ := mul_comm _ _
      _ ≤ _ := by rw [Real.cosh_eq]; linarith [Real.exp_nonneg (-(s*Real.cos θ))]
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) hδ.le
    intervalIntegrable_const (hC.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hsub := intervalIntegral.integral_mono_interval (μ:=volume) (show (0:ℝ) ≤ 0 by rfl) hδ.le hδπ
    (Eventually.of_forall fun θ => zero_le_one.trans (Real.one_le_cosh (s*Real.cos θ))) (hC.intervalIntegrable _ _)
  unfold besselI
  apply (le_div_iff₀ Real.pi_pos).2
  calc
    _ = δ*((1/2)*Real.exp ((1-δ^2/2)*s)) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ _ := hmono.trans hsub


private theorem besselI_measurable : Measurable besselI := by
  have h : Measurable (fun p : ℝ × ℝ => Real.cosh (p.1*Real.cos p.2)) := by fun_prop
  have hm := h.stronglyMeasurable.integral_prod_right' (ν:=angleVolume)
  have he : besselI = fun s => (∫ θ, Real.cosh (s*Real.cos θ) ∂angleVolume)/Real.pi := by
    funext s
    simp only [besselI, angleVolume, intervalIntegral.integral_of_le Real.pi_nonneg]
  rw [he]
  exact hm.measurable.div_const _

private theorem original_measurable (a b c : ℝ) : Measurable (original a b c) := by
  unfold original
  exact (((Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).mul
    (besselI_measurable.comp (measurable_const.mul measurable_id))).mul
    (besselK_measurable.comp (measurable_const.mul measurable_id))).div measurable_id

private theorem original_interval_integrable {a b c p q : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hp : 0 < p) (hpq : p ≤ q) : IntervalIntegrable (original a b c) volume p q := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
  let C := (Real.exp (b*q)*(c*p)⁻¹)/p
  have hC : IntegrableOn (fun _ : ℝ => C) (Ioc p q) := (intervalIntegrable_const (c:=C)).1
  apply hC.mono' (original_measurable a b c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hp.trans hx.1
  have hI := i_nonnegative_upper (mul_nonneg hb hx0.le)
  have hK := k_nonnegative_upper (mul_pos hc hx0)
  have hiu : besselI (b*x) ≤ Real.exp (b*q) := hI.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hb))
  have hku : besselK (c*x) ≤ (c*p)⁻¹ := hK.2.trans
    (inv_anti₀ (mul_pos hc hp) (mul_le_mul_of_nonneg_left hx.1.le hc.le))
  rw [Real.norm_eq_abs, original, abs_div, abs_mul, abs_mul, abs_of_nonneg hI.1, abs_of_nonneg hK.1, abs_of_pos hx0]
  have H : |Real.cos (a*x)| * besselI (b*x)*besselK (c*x) ≤ Real.exp (b*q)*(c*p)⁻¹ := by
    calc
      _ ≤ besselI (b*x)*besselK (c*x) := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hI.1 (Real.abs_cos_le_one _)) hK.1
      _ ≤ _ := mul_le_mul hiu hku hK.1 (Real.exp_nonneg _)
  exact (div_le_div_of_nonneg_right H hx0.le).trans (div_le_div_of_nonneg_left (by positivity) hp hx.1.le)

private theorem product_lower {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ x > 0, B*Real.exp (η*x) ≤ besselI (b*x)*besselK (c*x) := by
  have hb : 0 < b := hc.trans hbc
  let δ := (b-c)/(b+c+1)
  let I := δ/(2*Real.pi)
  let K := δ/(2*(1+δ)^2)
  let η := (b-c)/2
  have hden : 0 < b+c+1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbc) hden
  have hδ1 : δ ≤ 1 := (div_le_one hden).2 (by linarith)
  have hI : 0 < I := by unfold I; positivity
  have hK : 0 < K := by unfold K; positivity
  have hrate : η ≤ (1-δ^2/2)*b - (1+δ/2)*c := by
    have he : δ*(b+c+1) = b-c := by dsimp [δ]; field_simp [hden.ne']
    have hs : δ^2 ≤ δ := by rw [pow_two]; exact mul_le_of_le_one_left hδ.le hδ1
    have hh := mul_le_mul_of_nonneg_left hs hb.le
    dsimp [η]
    nlinarith
  refine ⟨I*K,η,mul_pos hI hK,by dsimp [η]; positivity,?_⟩
  intro x hx
  have hm := i_lower (mul_nonneg hb.le hx.le) hδ (hδ1.trans (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi))
  have hn := k_lower (mul_pos hc hx) hδ
  calc
    _ ≤ (I*K)*Real.exp (((1-δ^2/2)*b - (1+δ/2)*c)*x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hx.le)) (mul_nonneg hI.le hK.le)
    _ = (I*Real.exp ((1-δ^2/2)*(b*x))) * (K*Real.exp (-(1+δ/2)*(c*x))) := by
      rw [show ((1-δ^2/2)*b - (1+δ/2)*c)*x = (1-δ^2/2)*(b*x)+(-(1+δ/2)*(c*x)) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul hm hn (by positivity) (i_nonnegative_upper (mul_nonneg hb.le hx.le)).1

private theorem divergent_range {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hbc : c < b) :
    ¬ ∃ L : ℝ, Tendsto (upperPrimitive a b c) atTop (𝓝 L) := by
  have hb : 0 < b := hc.trans hbc
  obtain ⟨B,η,hB,hη,hproduct⟩ := product_lower hc hbc
  let X := fun n : ℕ => ((n+1:ℕ):ℝ)*((2*Real.pi)/a)
  let W := 1/a
  have hW : 0 < W := by dsimp [W]; positivity
  have hX : Tendsto X atTop atTop := by
    have h : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
    exact h.atTop_mul_const (by positivity)
  let J := fun n : ℕ => ∫ x in X n..(X n+W), original a b c x
  rintro ⟨L,hL⟩
  have hj : Tendsto J atTop (𝓝 0) := by
    have h := (hL.comp (tendsto_atTop_add_const_right atTop W hX)).sub (hL.comp hX)
    rw [sub_self] at h
    apply Tendsto.congr' _ h
    filter_upwards [hX.eventually_ge_atTop (1:ℝ)] with n hn
    have hX0 : 0 < X n := zero_lt_one.trans_le hn
    have hi₁ := original_interval_integrable (a:=a) hb.le hc zero_lt_one hn
    have hi₂ := original_interval_integrable (a:=a) hb.le hc hX0 (le_add_of_nonneg_right hW.le)
    change upperPrimitive a b c (X n+W) - upperPrimitive a b c (X n) = J n
    unfold upperPrimitive J
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, add_sub_cancel_left]
  have hLower : ∀ᶠ n in atTop, X n*(B*η^2*W/8) ≤ J n := by
    filter_upwards [hX.eventually_ge_atTop (max 1 W)] with n hn
    have hX0 : 0 < X n := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
    have hi := original_interval_integrable (a:=a) hb.le hc hX0 (le_add_of_nonneg_right hW.le)
    have hl (x : ℝ) (hx : x ∈ Icc (X n) (X n+W)) : B*η^2*(X n)/8 ≤ original a b c x := by
      have hx0 : 0 < x := hX0.trans_le hx.1
      have hcos : 1/2 ≤ Real.cos (a*x) := by
        have he : a*x = a*(x-X n) + ((n+1:ℕ):ℝ)*(2*Real.pi) := by dsimp [X]; field_simp [ha.ne']; ring
        rw [he, Real.cos_add_nat_mul_two_pi]
        have h0 : 0 ≤ a*(x-X n) := mul_nonneg ha.le (sub_nonneg.mpr hx.1)
        have h1 : a*(x-X n) ≤ 1 := by
          have H := mul_le_mul_of_nonneg_left (show x-X n ≤ W by linarith [hx.2]) ha.le
          have ho : a*W=1 := by dsimp [W]; field_simp [ha.ne']
          rwa [ho] at H
        have hh := pow_le_pow_left₀ h0 h1 2
        linarith [real_one_sub_cos_le (a*(x-X n))]
      have hK := hproduct x hx0
      have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hη.le)
      have hPow := Real.pow_div_factorial_le_exp (η*X n) (mul_nonneg hη.le hX0.le) 2
      norm_num [Nat.factorial] at hPow
      have hx2 : x ≤ 2*X n := by linarith [hx.2, (le_max_right 1 W).trans hn]
      have he : (B*η^2*(X n)/8)*x ≤ (1/2)*(B*Real.exp (η*(X n))) := by
        calc
          _ ≤ (B*η^2*X n/8)*(2*X n) := mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = (B/2)*((η*X n)^2/2) := by ring
          _ ≤ B/2*Real.exp (η*X n) := mul_le_mul_of_nonneg_left hPow (by positivity)
          _ = _ := by ring
      unfold original
      apply (le_div_iff₀ hx0).2
      apply he.trans
      have hK' := (mul_le_mul_of_nonneg_left hE hB.le).trans hK
      simpa only [mul_assoc] using mul_le_mul hcos hK' (by positivity)
        ((by norm_num : (0:ℝ) ≤ 1/2).trans hcos)
    have hh := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hW.le) intervalIntegrable_const hi hl
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hh
    exact (by convert hh using 1; ring)
  have hG := (hX.atTop_mul_const (show 0 < B*η^2*W/8 by positivity)).eventually_ge_atTop (2:ℝ)
  have hJ := hj.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hG.and (hLower.and hJ)).exists
  linarith


private theorem cutoff_diverges_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≤ c) :
    Tendsto (cutoff a b c) (𝓝[>] 0) atTop := by
  have hf := (convergent_range ha hb hc hbc).2
  have hg : Tendsto (fun ε : ℝ => 1/(c*ε)) (𝓝[>] 0) atTop := by
    have H := (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).atTop_mul_const (inv_pos.mpr hc)
    simpa only [one_div, mul_inv, mul_comm] using H
  apply tendsto_atTop.2
  intro M
  have hl := hf.eventually (lt_mem_nhds (show finitePart a b c-1 < finitePart a b c by linarith))
  filter_upwards [hl, hg.eventually_ge_atTop (M - finitePart a b c + 1)] with ε h₁ h₂
  linarith


theorem OMA.solution : type_of% @OMA.S_mo_215903.main := by
  intro a b c ha hb hc
  constructor
  · intro hbc
    obtain ⟨hI, hL⟩ := convergent_range ha hb hc hbc
    exact ⟨hI, hL, cutoff_diverges_zero ha hb hc hbc⟩
  · intro hbc
    exact divergent_range ha hc hbc
