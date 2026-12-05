import OMAStatements.S_mo_81812

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

open OMA.S_mo_81812

namespace BesselLaplace

noncomputable def coefficientIntegral (k n : ℕ) (b c : ℝ) (j : ℕ) : ℝ :=
  ((b/c)^j/(j.factorial:ℝ)) * (((k+j).factorial:ℝ)/((n+j).factorial:ℝ) / c^(k+1))

private theorem summable_powerTerm (k n : ℕ) (b x : ℝ) : Summable (fun j => powerTerm k n b j x) := by
  refine ((Real.summable_pow_div_factorial (abs b * abs x)).mul_left (|x|^k)).of_norm_bounded ?_
  intro j
  simp only [powerTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, pow_add, mul_pow]
  have hf : (1:ℝ) ≤ ((n+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+j)
  have hfac : (0:ℝ) < (j.factorial:ℝ) := by positivity
  have h : (|b|^j)/((j.factorial:ℝ)*((n+j).factorial:ℝ)) ≤ (|b|^j)/(j.factorial:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hfac (by nlinarith only [mul_nonneg hfac.le (sub_nonneg.mpr hf)])
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

private theorem measurable_seriesKernel (k n : ℕ) (b : ℝ) : Measurable (seriesKernel k n b) := by
  apply measurable_of_tendsto_metrizable (f := fun m x => ∑ j ∈ range m, powerTerm k n b j x)
  · intro m
    apply Finset.measurable_sum
    intro j _
    unfold powerTerm
    fun_prop
  · rw [tendsto_pi_nhds]
    intro x
    exact (summable_powerTerm k n b x).hasSum.tendsto_sum_nat

private theorem exp_moment_integrable (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x^k * Real.exp (-c*x)) (Ioi 0) := by
  simpa only [Real.rpow_natCast,Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := (k:ℝ)) (b := c)
      ((by norm_num : (-1:ℝ)<0).trans_le (Nat.cast_nonneg k)) zero_lt_one hc)

private theorem exp_moment_value (k : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioi (0:ℝ), x^k * Real.exp (-c*x)) = (k.factorial:ℝ)/c^(k+1) := by
  have H := integral_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (q := (k:ℝ)) (b := c)
    zero_lt_one ((by norm_num : (-1:ℝ)<0).trans_le (Nat.cast_nonneg k)) hc
  simp only [div_one,mul_one] at H
  rw [Real.rpow_neg hc.le,Real.Gamma_nat_eq_factorial] at H
  rw [← Nat.cast_succ,Real.rpow_natCast] at H
  simpa only [Real.rpow_natCast,Real.rpow_one,div_eq_mul_inv,mul_comm,Nat.succ_eq_add_one] using H

noncomputable def weightedTerm (k n : ℕ) (b c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-c*x)*powerTerm k n b j x

private theorem weightedTerm_integrable (k n : ℕ) (b : ℝ) {c : ℝ} (hc : 0<c) (j : ℕ) :
    IntegrableOn (weightedTerm k n b c j) (Ioi 0) := by
  have H : IntegrableOn (fun x : ℝ =>
      (b^j/((j.factorial:ℝ)*((n+j).factorial:ℝ)))*(x^(k+j)*Real.exp (-c*x))) (Ioi 0) :=
    (exp_moment_integrable (k+j) hc).const_mul _
  apply H.congr_fun ?_ measurableSet_Ioi
  intro x _
  unfold weightedTerm powerTerm
  ring

private theorem weightedTerm_integral (k n : ℕ) (b : ℝ) {c : ℝ} (hc : 0<c) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), weightedTerm k n b c j x) = coefficientIntegral k n b c j := by
  have H : weightedTerm k n b c j = fun x =>
      (b^j/((j.factorial:ℝ)*((n+j).factorial:ℝ)))*(x^(k+j)*Real.exp (-c*x)) := by
    funext x
    unfold weightedTerm powerTerm
    ring
  rw [H,integral_const_mul,exp_moment_value (k+j) hc]
  unfold coefficientIntegral
  rw [div_pow,show k+j+1=k+1+j by omega,pow_add]
  have hj : (j.factorial:ℝ) ≠ 0 := by positivity
  have hn : ((n+j).factorial:ℝ) ≠ 0 := by positivity
  field_simp [hc.ne',hj,hn]

private theorem weightedTerm_norm_integral (k n : ℕ) (b : ℝ) {c : ℝ} (hc : 0<c) (j : ℕ) :
    (∫ x in Ioi (0:ℝ), ‖weightedTerm k n b c j x‖) = coefficientIntegral k n |b| c j := by
  rw [← weightedTerm_integral k n |b| hc j]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  simp only [weightedTerm,powerTerm,Real.norm_eq_abs,abs_mul,abs_pow,abs_div,
    abs_of_nonneg hx0,abs_of_nonneg (Real.exp_pos _).le,Nat.abs_cast]

private theorem summable_coefficientIntegral {k n : ℕ} (hkn : k ≤ n) (b : ℝ) {c : ℝ} (hc : 0<c) :
    Summable (coefficientIntegral k n b c) := by
  refine ((Real.summable_pow_div_factorial (|b|/c)).mul_right (1/c^(k+1))).of_norm_bounded ?_
  intro j
  have hfac : ((k+j).factorial:ℝ) ≤ ((n+j).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hkn j)
  have H : ((k+j).factorial:ℝ)/((n+j).factorial:ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr hfac
  have h0 : 0 ≤ (|b|/c)^j/(j.factorial:ℝ) := by positivity
  simp only [coefficientIntegral,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast,abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H (by positivity)) h0

private theorem laplace_series {k n : ℕ} (hkn : k ≤ n) (b : ℝ) {c : ℝ} (hc : 0<c) :
    IntegrableOn (fun x => Real.exp (-c*x)*seriesKernel k n b x) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), Real.exp (-c*x)*seriesKernel k n b x) = ∑' j, coefficientIntegral k n b c j := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let F := weightedTerm k n b c
  have hi (j : ℕ) : Integrable (F j) μ := weightedTerm_integrable k n b hc j
  have hs : Summable fun j => ∫ x, ‖F j x‖ ∂μ := by
    simp_rw [show (fun j => ∫ x, ‖F j x‖ ∂μ) = coefficientIntegral k n |b| c from
      funext (weightedTerm_norm_integral k n b hc)]
    exact summable_coefficientIntegral hkn |b| hc
  have hnm (j : ℕ) : (∫⁻ x, ‖F j x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F j x‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi j).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [Real.enorm_eq_ofReal_abs,Real.norm_eq_abs]
  have hfin : (∑' j, ∫⁻ x, ‖F j x‖ₑ ∂μ) < ⊤ := by
    simp_rw [hnm]
    exact hs.tsum_ofReal_lt_top
  have hsum : (fun x => Real.exp (-c*x)*seriesKernel k n b x) = fun x => ∑' j, F j x := by
    funext x
    simp only [seriesKernel, F, weightedTerm, tsum_mul_left]
  refine ⟨?_,?_⟩
  · refine ⟨(Real.measurable_exp.comp (by fun_prop) |>.mul (measurable_seriesKernel k n b)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [congrFun hsum]
    refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm (f := fun j => F j x)) ?_
    rw [lintegral_tsum (fun j => (hi j).1.aemeasurable.enorm)]
    exact hfin
  · rw [hsum, (integral_tsum_of_summable_integral_norm hi hs).symm]
    change (∑' j, ∫ x in Ioi (0:ℝ), weightedTerm k n b c j x) = _
    simp only [weightedTerm_integral k n b hc]

end BesselLaplace

namespace BesselLaplace

private theorem exp_tsum (z : ℝ) : (∑' j : ℕ, z^j/(j.factorial:ℝ)) = Real.exp z := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

private theorem laplace_equal (n : ℕ) (b : ℝ) {c : ℝ} (hc : 0<c) :
    IntegrableOn (fun x => Real.exp (-c*x)*seriesKernel n n b x) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), Real.exp (-c*x)*seriesKernel n n b x) = laplaceValue n b c := by
  obtain ⟨hi,hv⟩ := laplace_series (le_rfl : n ≤ n) b hc
  refine ⟨hi, hv.trans ?_⟩
  unfold laplaceValue
  have hcoef (j : ℕ) : coefficientIntegral n n b c j = ((b/c)^j/(j.factorial:ℝ))/c^(n+1) := by
    simp [coefficientIntegral,div_self (by positivity : (((n+j).factorial):ℝ) ≠ 0),div_eq_mul_inv]
  simp only [hcoef]
  rw [tsum_div_const,exp_tsum]

private theorem exp_shifted_tsum (z : ℝ) :
    z*(∑' j : ℕ,z^j/((j+1).factorial:ℝ)) = Real.exp z-1 := by
  rw [← tsum_mul_left]
  simp_rw [← mul_div_assoc,← pow_succ']
  have H := (Real.summable_pow_div_factorial z).sum_add_tsum_nat_add 1
  rw [exp_tsum] at H
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at H
  linarith only [H]

private theorem laplace_normalized_J (α : ℝ) {s : ℝ} (hs : 0<s) :
    α*(∫ t in Ioi (0:ℝ), Real.exp (-s*t)*seriesKernel 0 1 (-α) t) = 1-Real.exp (-α/s) := by
  rw [(laplace_series (by decide : 0≤1) (-α) hs).2]
  have H (j : ℕ) : coefficientIntegral 0 1 (-α) s j = (-α/s)^j/((j+1).factorial:ℝ)/s := by
    unfold coefficientIntegral
    simp only [zero_add,pow_one]
    rw [add_comm 1 j]
    field_simp [hs.ne',show (j.factorial:ℝ) ≠ 0 by positivity]
  simp only [H,tsum_div_const]
  have he := exp_shifted_tsum (-α/s)
  linarith only [he,show -α/s*(∑' j : ℕ,(-α/s)^j/((j+1).factorial:ℝ)) =
    -(α*((∑' j : ℕ,(-α/s)^j/((j+1).factorial:ℝ))/s)) by ring]

private theorem kernel_nonneg (k n : ℕ) {b x : ℝ} (hb : 0≤b) (hx : 0≤x) : 0 ≤ seriesKernel k n b x := by
  unfold seriesKernel
  apply tsum_nonneg
  intro j
  unfold powerTerm
  positivity

private theorem norm_powerTerm (k n j : ℕ) (b x : ℝ) :
    ‖powerTerm k n b j x‖ = powerTerm k n |b| j |x| := by
  simp only [powerTerm,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast]

private theorem abs_kernel_le (k n : ℕ) (b x : ℝ) : |seriesKernel k n b x| ≤ seriesKernel k n |b| |x| := by
  have H : Summable (fun j => ‖powerTerm k n b j x‖) := by
    simp only [norm_powerTerm]
    exact summable_powerTerm k n |b| |x|
  have E := norm_tsum_le_tsum_norm H
  simp only [norm_powerTerm] at E
  simpa only [Real.norm_eq_abs,seriesKernel] using E

end BesselLaplace

namespace BesselLaplace

private theorem transport_core (n : ℕ) {b c α : ℝ} (hb : 0≤b) (hc : 0<c) (hα : 0≤α) :
    (∫ x in Ioi (0:ℝ), Real.exp (-α/(1+x))*Real.exp (-c*x)*seriesKernel n n b x) = transformed n b c α := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let H : ℝ → ℝ := fun x => Real.exp (-c*x)*seriesKernel n n b x
  let J : ℝ → ℝ := seriesKernel 0 1 (-α)
  let F : ℝ → ℝ → ℝ := fun x t => H x * (Real.exp (-(1+x)*t)*J t)
  have hH : Integrable H μ := (laplace_equal n b hc).1
  have hM : Integrable (fun t => Real.exp (-t)*seriesKernel 0 1 α t) μ := by
    change IntegrableOn (fun t => Real.exp (-t)*seriesKernel 0 1 α t) (Ioi (0:ℝ))
    simpa only [neg_one_mul] using (laplace_series (by decide : 0≤1) α (c := (1:ℝ)) zero_lt_one).1
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (hH.mul_prod hM).mono'
    · apply Measurable.aestronglyMeasurable
      have hmH : Measurable H := (Real.measurable_exp.comp (show Measurable (fun x : ℝ => -c*x) by fun_prop)).mul
        (measurable_seriesKernel n n b)
      have hmJ : Measurable J := measurable_seriesKernel 0 1 (-α)
      have hmE : Measurable (fun z : ℝ × ℝ => Real.exp (-(1+z.1)*z.2)) := by fun_prop
      exact (hmH.comp measurable_fst).mul (hmE.mul (hmJ.comp measurable_snd))
    · have hpos : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, 0 < z.1 ∧ 0 < z.2 := by
        have hs : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
          (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
        apply (Measure.ae_prod_iff_ae_ae hs).2
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
        exact ⟨hx,ht⟩
      filter_upwards [hpos] with z hz
      have hH0 : 0≤H z.1 := mul_nonneg (Real.exp_pos _).le (kernel_nonneg n n hb hz.1.le)
      have hE : Real.exp (-(1+z.1)*z.2) ≤ Real.exp (-z.2) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg hz.1.le hz.2.le]
      have hJ : |J z.2| ≤ seriesKernel 0 1 α z.2 := by
        simpa only [J, abs_neg, abs_of_nonneg hα, abs_of_pos hz.2] using abs_kernel_le 0 1 (-α) z.2
      change |H z.1*(Real.exp (-(1+z.1)*z.2)*J z.2)| ≤ H z.1*(Real.exp (-z.2)*seriesKernel 0 1 α z.2)
      rw [abs_mul (H z.1),abs_of_nonneg hH0,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hE hJ (abs_nonneg _) (Real.exp_pos _).le) hH0
  have hinner : Integrable (fun x => ∫ t, F x t ∂μ) μ := hF.integral_prod_left
  have hx (x : ℝ) (hx0 : 0<x) :
      Real.exp (-α/(1+x))*Real.exp (-c*x)*seriesKernel n n b x = H x - α*(∫ t, F x t ∂μ) := by
    have hl := laplace_normalized_J α (show 0<1+x by positivity)
    have he : Real.exp (-α/(1+x)) = 1-α*(∫ t in Ioi (0:ℝ), Real.exp (-(1+x)*t)*J t) := by
      change α*(∫ t in Ioi (0:ℝ), Real.exp (-(1+x)*t)*J t) = _ at hl
      linarith only [hl]
    rw [he]
    have hfInt : (∫ t, F x t ∂μ) = H x*(∫ t in Ioi (0:ℝ), Real.exp (-(1+x)*t)*J t) :=
      integral_const_mul _ _
    rw [hfInt]
    unfold H
    ring
  have ht (t : ℝ) (ht0 : 0<t) : (∫ x, F x t ∂μ) = Real.exp (-t)*J t*laplaceValue n b (c+t) := by
    have heq : (fun x => F x t) = fun x => (Real.exp (-t)*J t)*(Real.exp (-(c+t)*x)*seriesKernel n n b x) := by
      funext x
      unfold F H
      calc
        _ = Real.exp (-c*x + (-(1+x)*t))*(seriesKernel n n b x*J t) := by rw [Real.exp_add]; ring
        _ = _ := by
          rw [show -c*x + (-(1+x)*t) = -t+(-(c+t)*x) by ring,Real.exp_add]
          ring
    rw [heq,integral_const_mul]
    change Real.exp (-t)*J t*(∫ x in Ioi (0:ℝ), Real.exp (-(c+t)*x)*seriesKernel n n b x) = _
    rw [(laplace_equal n b (add_pos hc ht0)).2]
  calc
    _ = ∫ x, (H x - α*(∫ t, F x t ∂μ)) ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact hx
    _ = (∫ x, H x ∂μ) - α*(∫ x, ∫ t, F x t ∂μ ∂μ) := by
      rw [integral_sub hH (hinner.const_mul α),integral_const_mul]
    _ = _ := by
      unfold transformed transformIntegrand
      rw [integral_integral_swap hF]
      have he := (laplace_equal n b hc).2
      change (∫ x, H x ∂μ) = _ at he
      rw [he]
      congr 2
      exact setIntegral_congr_fun measurableSet_Ioi ht

end BesselLaplace

namespace BesselLaplace

private theorem translate_indicator (f : ℝ → ℝ) :
    ((Ioi (1:ℝ)).indicator f) ∘ (·+1) = (Ioi (0:ℝ)).indicator (fun x => f (x+1)) := by
  funext x
  have he : x+1 ∈ Ioi (1:ℝ) ↔ x ∈ Ioi (0:ℝ) := by simp
  by_cases hx : x ∈ Ioi (0:ℝ)
  · simp only [Function.comp_apply,indicator_of_mem (he.mpr hx),indicator_of_mem hx]
  · simp only [Function.comp_apply,indicator_of_notMem (mt he.mp hx),indicator_of_notMem hx]

private theorem translate_integrable (f : ℝ → ℝ) :
    IntegrableOn (fun x => f (x+1)) (Ioi (0:ℝ)) ↔ IntegrableOn f (Ioi (1:ℝ)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    ← translate_indicator]
  exact (measurePreserving_add_right (volume : Measure ℝ) 1).integrable_comp_emb
    (MeasurableEquiv.addRight (1:ℝ)).measurableEmbedding

private theorem translate_integral (f : ℝ → ℝ) :
    (∫ x in Ioi (1:ℝ), f x) = ∫ t in Ioi (0:ℝ), f (t+1) := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  have H := (integral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi (1:ℝ)).indicator f) 1).symm
  change _ = (∫ x, (((Ioi (1:ℝ)).indicator f) ∘ (·+1)) x) at H
  rw [translate_indicator] at H
  exact H

private theorem unshifted_integrable (n : ℕ) {b c α : ℝ} (hc : 0<c) (hα : 0≤α) :
    IntegrableOn (unshifted n b c α) (Ioi (0:ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  change Integrable (unshifted n b c α) μ
  have Hf : Integrable (fun x => Real.exp (-c*x)*seriesKernel n n b x) μ := (laplace_equal n b hc).1
  apply Hf.mono
  · apply Measurable.aestronglyMeasurable
    have H : Measurable (fun x : ℝ => Real.exp (-α/(1+x))*Real.exp (-c*x)) := by fun_prop
    exact H.mul (measurable_seriesKernel n n b)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have hxp : 0 < x := mem_Ioi.mp hx
    have he : Real.exp (-α/(1+x)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by linarith))
    unfold unshifted
    rw [mul_assoc, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) he

private theorem shifted_translate (n : ℕ) (b c α x : ℝ) : shifted n b c α (x+1) = Real.exp (-c)*unshifted n b c α x := by
  unfold shifted unshifted
  rw [show x+1-1=x by ring, show -c*(x+1)=(-c)+(-c*x) by ring,Real.exp_add,
    show x+1=1+x by ring]
  ring

private theorem seriesKernel_compact_bound (k n : ℕ) (b x : ℝ) (hx : |x|≤1) :
    |seriesKernel k n b x| ≤ Real.exp |b| := by
  refine (abs_kernel_le k n b x).trans ?_
  rw [← exp_tsum]
  unfold seriesKernel
  refine (summable_powerTerm k n |b| |x|).tsum_le_tsum (fun j => ?_) (Real.summable_pow_div_factorial |b|)
  unfold powerTerm
  have hfac : (1:ℝ) ≤ ((n+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+j)
  have hpos : (0:ℝ) < (j.factorial:ℝ) := by positivity
  calc
    _ ≤ |b|^j/((j.factorial:ℝ)*((n+j).factorial:ℝ))*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact div_le_div_of_nonneg_left (by positivity) hpos
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hpos.le)

private theorem shifted_compact_integrable (n : ℕ) {b c α : ℝ} (hc : 0<c) (hα : 0≤α) :
    IntegrableOn (shifted n b c α) (Ioc (0:ℝ) 1) := by
  apply (integrable_const (Real.exp |b|) : Integrable _ ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))).mono'
  · apply Measurable.aestronglyMeasurable
    have H : Measurable (fun x : ℝ => Real.exp (-α/x)*Real.exp (-c*x)) := by fun_prop
    exact H.mul ((measurable_seriesKernel n n b).comp (by fun_prop))
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have he1 : Real.exp (-α/x) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hx0.le)
    have he2 : Real.exp (-c*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc.le hx0.le])
    have hxs : |x-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩
    have hnum := seriesKernel_compact_bound n n b (x-1) hxs
    unfold shifted
    simp only [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
    have hE : Real.exp (-α/x)*Real.exp (-c*x) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le he1).trans he2
    exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans hnum

private theorem shifted_compact_value (n : ℕ) (b c α : ℝ) :
    (∫ x in Ioc (0:ℝ) 1, shifted n b c α x) = Real.exp (-c)*compactCorrection n b c α := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have H := intervalIntegral.integral_comp_sub_left (f := shifted n b c α) (a := (0:ℝ)) (b := 1) 1
  simp only [sub_self,sub_zero] at H
  rw [← H,compactCorrection,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  unfold shifted
  dsimp only
  rw [show 1-x-1= -x by ring,show -c*(1-x)= -c+c*x by ring,Real.exp_add]
  ring

private theorem shifted_value (n : ℕ) {b c α : ℝ} (hb : 0≤b) (hc : 0<c) (hα : 0≤α) :
    (∫ x in Ioi (0:ℝ), shifted n b c α x) =
      Real.exp (-c)*(transformed n b c α+compactCorrection n b c α) := by
  have hL : IntegrableOn (shifted n b c α) (Ioc (0:ℝ) 1) := shifted_compact_integrable n hc hα
  have hR : IntegrableOn (shifted n b c α) (Ioi (1:ℝ)) := by
    apply (translate_integrable _).mp
    simp only [shifted_translate]
    exact (unshifted_integrable n hc hα).const_mul _
  have hE : (∫ x in Ioi (1:ℝ), shifted n b c α x) = Real.exp (-c)*transformed n b c α := by
    rw [translate_integral, integral_congr_ae (Eventually.of_forall (shifted_translate n b c α)), integral_const_mul]
    exact congrArg (Real.exp (-c)*·) (transport_core n hb hc hα)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hL hR,shifted_compact_value,hE]
  ring

end BesselLaplace

namespace BesselLaplace

/-- The combined product is independent of the chosen square root of the radial variable. -/
private theorem combined_branch (n : ℕ) {b x : ℝ} (hb : 0≤b) {w : ℂ} (hw : w^2 = (x:ℂ)) :
    w^n*modifiedI n (2*(Real.sqrt b : ℂ)*w) = ((Real.sqrt b)^n*seriesKernel n n b x : ℝ) := by
  unfold modifiedI seriesKernel
  rw [Complex.ofReal_mul,Complex.ofReal_tsum,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro j
  have hb' : (Real.sqrt b:ℂ)^2 = (b:ℂ) := by exact_mod_cast Real.sq_sqrt hb
  have hw' : w^(n+2*j)*w^n = (x:ℂ)^(n+j) := by
    rw [← pow_add,show n+2*j+n=2*(n+j) by omega,pow_mul,hw]
  have he : (((Real.sqrt b:ℂ)*w)^(n+2*j))*w^n =
      (Real.sqrt b:ℂ)^n*(b:ℂ)^j*(x:ℂ)^(n+j) := by
    rw [mul_pow,pow_add (Real.sqrt b:ℂ) n (2*j),pow_mul (Real.sqrt b:ℂ) 2 j,hb',mul_assoc,hw']
  rw [show (2*(Real.sqrt b:ℂ)*w)/2=(Real.sqrt b:ℂ)*w by ring]
  unfold powerTerm
  push_cast
  rw [← mul_div_assoc,mul_comm (w^n),he]
  ring

end BesselLaplace

namespace BesselLaplace

private theorem laplaceValue_pos (n : ℕ) (b : ℝ) {c : ℝ} (hc : 0<c) : 0 < laplaceValue n b c := by
  unfold laplaceValue
  positivity

private theorem laplaceValue_antitone (n : ℕ) {b c d : ℝ} (hb : 0≤b) (hc : 0<c) (hcd : c≤d) :
    laplaceValue n b d ≤ laplaceValue n b c := by
  unfold laplaceValue
  have hnum := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hb hc hcd)
  exact (div_le_div_of_nonneg_right hnum (pow_nonneg (hc.le.trans hcd) _)).trans
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hc _) (pow_le_pow_left₀ hc.le hcd _))

private theorem transform_tail_bound (n : ℕ) {b c α T : ℝ} (hb : 0≤b) (hc : 0<c) (hα : 0≤α) (hT : 0≤T) :
    |α*(∫ t in Ioi T, transformIntegrand n b c α t)| ≤
      laplaceValue n b c*Real.exp (-T/2)*(Real.exp (2*α)-1) := by
  let A := laplaceValue n b c*Real.exp (-T/2)
  let W : ℝ → ℝ := fun t => Real.exp (-(1/2:ℝ)*t)*seriesKernel 0 1 α t
  have hA : 0≤A := mul_nonneg (laplaceValue_pos n b hc).le (Real.exp_pos _).le
  have hW : IntegrableOn W (Ioi (0:ℝ)) := (laplace_series (by decide : 0≤1) α (by norm_num : (0:ℝ)<1/2)).1
  have hWT := hW.mono_set (Ioi_subset_Ioi hT)
  have hpoint (t : ℝ) (ht : t ∈ Ioi T) : |transformIntegrand n b c α t| ≤ A*W t := by
    have htT : T < t := mem_Ioi.mp ht
    have ht0 : 0<t := hT.trans_lt htT
    have he : Real.exp (-t) ≤ Real.exp (-T/2)*Real.exp (-(1/2:ℝ)*t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hl := laplaceValue_antitone n hb hc (show c≤c+t by linarith)
    have hj : |seriesKernel 0 1 (-α) t| ≤ seriesKernel 0 1 α t := by
      simpa only [abs_neg,abs_of_nonneg hα,abs_of_pos ht0] using abs_kernel_le 0 1 (-α) t
    unfold transformIntegrand
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (laplaceValue_pos n b (add_pos hc ht0))]
    calc
      _ ≤ (Real.exp (-T/2)*Real.exp (-(1/2:ℝ)*t))*seriesKernel 0 1 α t*laplaceValue n b c := by
        apply mul_le_mul _ hl (laplaceValue_pos n b (add_pos hc ht0)).le
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (kernel_nonneg 0 1 hα ht0.le))
        exact mul_le_mul he hj (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = _ := by unfold A W; ring
  have hAW : IntegrableOn (fun t => A*W t) (Ioi T) := hWT.const_mul A
  have hF : IntegrableOn (transformIntegrand n b c α) (Ioi T) := by
    apply Integrable.mono' hAW
    · apply Measurable.aestronglyMeasurable
      have he : Measurable (fun t : ℝ => Real.exp (-t)) := by fun_prop
      have hl : Measurable (fun t : ℝ => laplaceValue n b (c+t)) := by unfold laplaceValue; fun_prop
      exact (he.mul (measurable_seriesKernel 0 1 (-α))).mul hl
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact_mod_cast hpoint t ht
  have hfull : (∫ t in Ioi T,W t) ≤ ∫ t in Ioi (0:ℝ), W t := by
    apply setIntegral_mono_set hW _ (Filter.Eventually.of_forall fun t ht => Ioi_subset_Ioi hT ht)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (kernel_nonneg 0 1 hα (mem_Ioi.mp ht).le)
  have hexp : α*(∫ t in Ioi (0:ℝ), W t) = Real.exp (2*α)-1 := by
    have he := laplace_normalized_J (-α) (by norm_num : (0:ℝ)<1/2)
    simp only [neg_neg] at he
    rw [show α/(1/2:ℝ)=2*α by ring] at he
    change -α*(∫ t in Ioi (0:ℝ), W t) = _ at he
    linarith only [he]
  rw [abs_mul, abs_of_nonneg hα]
  calc
    _ ≤ α*(∫ t in Ioi T, |transformIntegrand n b c α t|) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := (volume : Measure ℝ).restrict (Ioi T)) (transformIntegrand n b c α))) hα
    _ ≤ α*(∫ t in Ioi T, A*W t) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on hF.abs hAW measurableSet_Ioi hpoint) hα
    _ = (α*A)*(∫ t in Ioi T,W t) := by
      rw [integral_const_mul]
      ring
    _ ≤ (α*A)*(∫ t in Ioi (0:ℝ),W t) := mul_le_mul_of_nonneg_left hfull (mul_nonneg hα hA)
    _ = _ := by rw [mul_comm α A,mul_assoc,hexp]

end BesselLaplace


theorem OMA.solution : type_of% @OMA.S_mo_81812.main := by
  refine ⟨fun n b x hb w hw => BesselLaplace.combined_branch n hb hw, ?_⟩
  intro n b c α hb hc hα
  exact ⟨BesselLaplace.transport_core n hb hc hα, BesselLaplace.shifted_value n hb hc hα,
    fun T hT => BesselLaplace.transform_tail_bound n hb hc hα hT⟩
