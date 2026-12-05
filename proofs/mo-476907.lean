import OMAStatements.S_mo_476907

open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_476907

private noncomputable def changeVar (s : ℝ) : ℝ := (s-s⁻¹)/2
private noncomputable def jacobian (s : ℝ) : ℝ := (1+(s⁻¹)^2)/2

private theorem inverse_lt_one {s : ℝ} (hs : 1 < s) : s⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ hs

private theorem changeVar_pos {s : ℝ} (hs : 1 < s) : 0 < changeVar s := by
  unfold changeVar
  linarith [inverse_lt_one hs]

private theorem jacobian_le_one {s : ℝ} (hs : 1 < s) : jacobian s ≤ 1 := by
  have h0 := inv_nonneg.mpr (zero_lt_one.trans hs).le
  have h1 := (inverse_lt_one hs).le
  have h2 := pow_le_pow_left₀ h0 h1 2
  unfold jacobian
  have h3 : s⁻¹ ^ 2 ≤ 1 := h2.trans_eq (one_pow 2)
  linarith

private theorem jacobian_pos (s : ℝ) : 0 < jacobian s := by
  unfold jacobian
  positivity

private theorem changeVar_deriv {s : ℝ} (hs : 1 < s) : HasDerivAt changeVar (jacobian s) s := by
  have h0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  have h := ((hasDerivAt_id s).sub ((hasDerivAt_id s).inv h0)).div_const (2:ℝ)
  change HasDerivAt changeVar ((1 - -1/s^2)/2) s at h
  have he : (1 - -1/s^2)/2 = jacobian s := by unfold jacobian; field_simp; ring
  rwa [he] at h

private theorem changeVar_inj : InjOn changeVar (Ioi (1:ℝ)) := by
  apply StrictMonoOn.injOn
  intro s hs t ht hst
  have hlo : 0 < s := zero_lt_one.trans hs
  have hh := inv_anti₀ hlo hst.le
  unfold changeVar
  linarith

private theorem sqrt_changeVar {s : ℝ} (hs : 1 < s) :
    Real.sqrt (1+(changeVar s)^2) = (s+s⁻¹)/2 := by
  have h0 : 0 < s := zero_lt_one.trans hs
  have he : 1+(changeVar s)^2 = ((s+s⁻¹)/2)^2 := by
    unfold changeVar
    field_simp
    ring
  rw [he, Real.sqrt_sq (by positivity)]

private theorem beta_changeVar {s : ℝ} (hs : 1 < s) : beta (changeVar s) = -s⁻¹ := by
  rw [beta, sqrt_changeVar hs]
  unfold changeVar
  ring

private theorem changeVar_image : changeVar '' Ioi (1:ℝ) = Ioi (0:ℝ) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact changeVar_pos hs
  · intro hx
    have hx0 : 0 < x := hx
    let r := Real.sqrt (1+x^2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    have hr : 1 ≤ r := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h hr0 (by decide : 2 ≠ 0)
      nlinarith [sq_nonneg x]
    let s := x+r
    have hs : 1 < s := by dsimp [s]; linarith
    refine ⟨s, hs, ?_⟩
    have hne : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hi : s⁻¹ = r-x := by
      have hc : (r-x)*s = 1 := by dsimp [s]; nlinarith
      simpa [one_div] using ((eq_div_iff hne).2 hc).symm
    unfold changeVar
    rw [hi]
    dsimp [s]
    ring

private theorem norm_rotation (φ : ℝ) : ‖phaseFactor φ‖ = 1 := by
  simp [phaseFactor, Complex.norm_exp, Complex.mul_re]

private noncomputable def decay (L s : ℝ) : ℝ :=
  (s^2)⁻¹ * Real.exp (-2*changeVar s*L)

private theorem decay_nonneg (L s : ℝ) : 0 ≤ decay L s := by unfold decay; positivity

private theorem decay_le_inv_sq {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) :
    decay L s ≤ (s^2)⁻¹ := by
  unfold decay
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [changeVar_pos hs]) hL

private theorem decay_lt_one {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) : decay L s < 1 := by
  apply (decay_le_inv_sq hL hs).trans_lt
  apply inv_lt_one_of_one_lt₀
  simpa using pow_lt_pow_left₀ hs zero_le_one (by decide : 2 ≠ 0)

private theorem transformed_kernel (φ L : ℝ) {s : ℝ} (hs : 1 < s) :
    logKernel φ L (changeVar s) = Complex.log (1 + phaseFactor φ * (decay L s:ℂ)) := by
  have hexp : Complex.exp (Complex.I*(φ:ℂ) - ((2*changeVar s*L:ℝ):ℂ)) =
      phaseFactor φ * (Real.exp (-2*changeVar s*L):ℂ) := by
    rw [phaseFactor, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    congr 3
    ring
  rw [logKernel, beta_changeVar hs, hexp]
  unfold decay
  push_cast
  ring

private theorem inv_pow_integrable (n : ℕ) (hn : 1 < n) :
    IntegrableOn (fun s : ℝ => (s^n)⁻¹) (Ioi (1:ℝ)) := by
  have h : -(n:ℝ) < -1 := by exact_mod_cast (neg_lt_neg (show (1:ℤ) < n by exact_mod_cast hn))
  apply (integrableOn_Ioi_rpow_of_lt h zero_lt_one).congr_fun _ measurableSet_Ioi
  intro s hs
  change s ^ (-(n:ℝ)) = (s^n)⁻¹
  rw [Real.rpow_neg (zero_lt_one.trans hs).le, Real.rpow_natCast]

private theorem inv_pow_integral (n : ℕ) (hn : 1 < n) :
    (∫ s in Ioi (1:ℝ), (s^n)⁻¹) = 1/((n:ℝ)-1) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h : -(n:ℝ) < -1 := by linarith
  calc
    _ = ∫ s in Ioi (1:ℝ), s ^ (-(n:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change (s^n)⁻¹ = s ^ (-(n:ℝ))
      rw [Real.rpow_neg (zero_lt_one.trans hs).le, Real.rpow_natCast]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow]
      have he : -(n:ℝ)+1 = -((n:ℝ)-1) := by ring
      rw [he, div_neg, neg_div, neg_neg]


private noncomputable def weight (k : ℕ) (L s : ℝ) : ℝ := jacobian s * (decay L s)^k

private theorem weight_nonneg (k : ℕ) (L s : ℝ) : 0 ≤ weight k L s :=
  mul_nonneg (jacobian_pos _).le (pow_nonneg (decay_nonneg _ _) _)

private theorem weight_bound {k : ℕ} {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) :
    weight k L s ≤ (s^(2*k))⁻¹ := by
  have ha := pow_le_pow_left₀ (decay_nonneg L s) (decay_le_inv_sq hL hs) k
  calc
    weight k L s ≤ (decay L s)^k := mul_le_of_le_one_left (pow_nonneg (decay_nonneg _ _) _) (jacobian_le_one hs)
    _ ≤ _ := by simpa only [inv_pow, ← pow_mul] using ha

private theorem weight_measurable (k : ℕ) (L : ℝ) : Measurable (weight k L) := by
  unfold weight jacobian decay changeVar
  fun_prop

private theorem weight_integrable {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 ≤ L) :
    IntegrableOn (weight k L) (Ioi (1:ℝ)) := by
  apply (inv_pow_integrable (2*k) (by omega)).mono' (weight_measurable _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ _)]
  exact weight_bound hL hs

private theorem weight_integral_bounds {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 ≤ L) :
    0 ≤ (∫ s in Ioi (1:ℝ), weight k L s) ∧
      (∫ s in Ioi (1:ℝ), weight k L s) ≤ 1/(k:ℝ) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ _ => weight_nonneg _ _ _), ?_⟩
  have h := setIntegral_mono_on (weight_integrable hk hL) (inv_pow_integrable (2*k) (by omega))
    measurableSet_Ioi (fun _ hs => weight_bound hL hs)
  rw [inv_pow_integral (2*k) (by omega)] at h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply h.trans
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

private noncomputable def phasePower (φ : ℝ) (n : ℕ) : ℂ := (-phaseFactor φ)^(n+1)/(n+1:ℂ)

private theorem norm_phasePower (φ : ℝ) (n : ℕ) : ‖phasePower φ n‖ = 1/((n:ℝ)+1) := by
  unfold phasePower
  rw [norm_div, norm_pow, norm_neg, norm_rotation, one_pow]
  have h := Complex.norm_natCast (n+1)
  simpa using congrArg (fun x : ℝ => 1/x) h

private noncomputable def outerTerm (φ L : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  phasePower φ n * (weight (n+1) L s:ℂ)

private theorem outer_measurable (φ L : ℝ) (n : ℕ) : Measurable (outerTerm φ L n) := by
  unfold outerTerm
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (weight_measurable _ _))

private theorem outer_integrable (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    IntegrableOn (outerTerm φ L n) (Ioi (1:ℝ)) := by
  have h := weight_integrable (show 0 < n+1 by omega) hL
  exact h.ofReal.const_mul _

private theorem outer_norm_integral (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    (∫ s in Ioi (1:ℝ), ‖outerTerm φ L n s‖) ≤ 1/((n:ℝ)+1)^2 := by
  simp only [outerTerm, norm_mul, norm_phasePower, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _ _ _), integral_const_mul]
  have h := (weight_integral_bounds (show 0 < n+1 by omega) hL).2
  rw [Nat.cast_add, Nat.cast_one] at h
  calc
    _ ≤ (1/((n:ℝ)+1))*(1/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← pow_two, one_div_pow]

private theorem outer_pointwise (φ : ℝ) {L s : ℝ} (hL : 0 ≤ L) (hs : 1 < s) :
    (∑' n, outerTerm φ L n s) = -(jacobian s • logKernel φ L (changeVar s)) := by
  let z := -phaseFactor φ * (decay L s:ℂ)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, norm_rotation, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (decay_nonneg _ _)] using decay_lt_one hL hs
  have h := (Complex.hasSum_taylorSeries_neg_log' hz).mul_right (jacobian s:ℂ)
  have he (n : ℕ) : z^(n+1)/(n+1:ℂ) * (jacobian s:ℂ) = outerTerm φ L n s := by
    simp only [z, mul_pow, outerTerm, weight, phasePower, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [he] at h
  rw [h.tsum_eq, transformed_kernel φ L hs]
  have hzz : 1-z = 1+phaseFactor φ * (decay L s:ℂ) := by dsimp [z]; ring
  rw [hzz]
  change -Complex.log _ * (jacobian s:ℂ) = -((jacobian s:ℂ) * Complex.log _)
  ring


private theorem summable_tsum_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure ℝ} {F : ℕ → ℝ → E} (hM : ∀ n, Measurable (F n))
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable fun n => ∫ x, ‖F n x‖ ∂μ) :
    Integrable (fun x => ∑' n, F n x) μ := by
  have hnm (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp
  have hfin : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ) < ⊤ := by
    simp_rw [hnm]
    exact hs.tsum_ofReal_lt_top
  refine ⟨(Measurable.tsum hM).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm (f := fun n => F n x)) ?_
  rw [lintegral_tsum (fun n => (hi n).1.aemeasurable.enorm)]
  exact hfin

private theorem inv_sq_summable : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_pow (p:=2)).2 (by decide)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

private theorem outer_norm_summable (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Summable fun n => ∫ s in Ioi (1:ℝ), ‖outerTerm φ L n s‖ :=
  inv_sq_summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (outer_norm_integral φ hL)

private theorem outer_expansion (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (logKernel φ L) (Ioi (0:ℝ)) ∧
      energy φ L = (∑' n, (phasePower φ n).re * (∫ s in Ioi (1:ℝ), weight (n+1) L s))/Real.pi := by
  let F := outerTerm φ L
  let g := fun s => jacobian s • logKernel φ L (changeVar s)
  let h := fun s => -∑' n, F n s
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi (1:ℝ)) := outer_integrable φ hL n
  have hsum := outer_norm_summable φ hL
  have hh : IntegrableOn h (Ioi (1:ℝ)) :=
    (summable_tsum_integrable (outer_measurable φ L) hi hsum).neg
  have he (s : ℝ) (hs : s ∈ Ioi (1:ℝ)) : h s = g s := by
    dsimp [h, g]
    rw [outer_pointwise φ hL hs, neg_neg]
    rfl
  have hg := hh.congr_fun he measurableSet_Ioi
  have him := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun _ hs => (changeVar_deriv hs).hasDerivWithinAt) changeVar_inj (logKernel φ L)
  rw [changeVar_image] at him
  refine ⟨him.mpr (hg.congr_fun (fun s _ => by dsimp [g]; rw [abs_of_pos (jacobian_pos s)]) measurableSet_Ioi), ?_⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun _ hs => (changeVar_deriv hs).hasDerivWithinAt) changeVar_inj (logKernel φ L)
  rw [changeVar_image] at hsub
  simp_rw [abs_of_pos (jacobian_pos _)] at hsub
  have hh' : (∫ s in Ioi (1:ℝ), g s) = -∑' n, ∫ s in Ioi (1:ℝ), F n s := by
    rw [← setIntegral_congr_fun measurableSet_Ioi he]
    unfold h
    rw [integral_neg, ← integral_tsum_of_summable_integral_norm hi hsum]
  have hc : Summable (fun n => ∫ s in Ioi (1:ℝ), F n s) :=
    hsum.of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  have hre := Complex.reCLM.map_tsum hc
  change (∑' n, ∫ s in Ioi (1:ℝ), F n s).re = ∑' n, (∫ s in Ioi (1:ℝ), F n s).re at hre
  unfold energy
  rw [hsub]
  change -(∫ s in Ioi (1:ℝ), g s).re / Real.pi = _
  rw [hh', Complex.neg_re, neg_neg, hre]
  congr 1
  apply tsum_congr
  intro n
  unfold F outerTerm
  rw [integral_const_mul, integral_complex_ofReal, Complex.mul_re]
  simp


private noncomputable def eTerm (m : ℕ) (z s : ℝ) : ℝ := Real.exp (-z*s)*(s^m)⁻¹

private theorem eTerm_nonneg (m : ℕ) (z : ℝ) {s : ℝ} (hs : 1 < s) : 0 ≤ eTerm m z s := by
  have h0 := zero_lt_one.trans hs
  unfold eTerm
  positivity

private theorem eTerm_bound (m : ℕ) {z s : ℝ} (hz : 0 ≤ z) (hs : 1 < s) :
    eTerm m z s ≤ (s^m)⁻¹ := by
  have h0 := zero_lt_one.trans hs
  unfold eTerm
  apply mul_le_of_le_one_left (by positivity)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) h0.le)

private theorem eTerm_integrable {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (eTerm m z) (Ioi (1:ℝ)) := by
  apply (inv_pow_integrable m hm).mono' (show Measurable (eTerm m z) from by unfold eTerm; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (eTerm_nonneg m z hs)]
  exact eTerm_bound m hz hs

private theorem expIntegral_bounds {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ expIntegral m z ∧ expIntegral m z ≤ 1/((m:ℝ)-1) := by
  change 0 ≤ (∫ s in Ioi (1:ℝ), eTerm m z s) ∧ _
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ hs => eTerm_nonneg m z hs), ?_⟩
  have h := setIntegral_mono_on (eTerm_integrable hm hz) (inv_pow_integrable m hm)
    measurableSet_Ioi (fun _ hs => eTerm_bound m hz hs)
  rw [inv_pow_integral m hm] at h
  exact h

private noncomputable def expTerm (z : ℝ) (j : ℕ) : ℝ := z^j/(j.factorial:ℝ)

private theorem expTerm_nonneg {z : ℝ} (h : 0 ≤ z) (j : ℕ) : 0 ≤ expTerm z j := by
  unfold expTerm
  positivity

private theorem exp_series (z : ℝ) : (∑' j, expTerm z j) = Real.exp z := by
  simp only [expTerm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private noncomputable def innerTerm (k : ℕ) (z : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  expTerm z j * (eTerm (2*k+j) z s + eTerm (2*k+j+2) z s)

private theorem inner_integrable {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    IntegrableOn (innerTerm k z j) (Ioi (1:ℝ)) := by
  exact ((eTerm_integrable (show 1 < 2*k+j by omega) hz).add
    (eTerm_integrable (show 1 < 2*k+j+2 by omega) hz)).const_mul _

private theorem inner_integral {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    (∫ s in Ioi (1:ℝ), innerTerm k z j s) =
      expTerm z j * (expIntegral (2*k+j) z + expIntegral (2*k+j+2) z) := by
  unfold innerTerm
  rw [integral_const_mul, integral_add (eTerm_integrable (by omega) hz) (eTerm_integrable (by omega) hz)]
  rfl

private theorem inner_norm_summable {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun j => ∫ s in Ioi (1:ℝ), ‖innerTerm k z j s‖) := by
  apply ((Real.summable_pow_div_factorial z).mul_right (2/(k:ℝ))).of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro j
  have he : (∫ s in Ioi (1:ℝ), ‖innerTerm k z j s‖) = ∫ s in Ioi (1:ℝ), innerTerm k z j s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact Real.norm_of_nonneg (mul_nonneg (expTerm_nonneg hz j)
      (add_nonneg (eTerm_nonneg _ _ hs) (eTerm_nonneg _ _ hs)))
  rw [he, inner_integral hk hz]
  apply mul_le_mul_of_nonneg_left _ (expTerm_nonneg hz j)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bound (m : ℕ) (hm : 1 < m) (hm' : 2*k ≤ m) : expIntegral m z ≤ 1/(k:ℝ) := by
    apply (expIntegral_bounds hm hz).2.trans
    apply one_div_le_one_div_of_le (by positivity)
    have h : 2*(k:ℝ) ≤ m := by exact_mod_cast hm'
    linarith
  have h1 := bound (2*k+j) (by omega) (by omega)
  have h2 := bound (2*k+j+2) (by omega) (by omega)
  exact (add_le_add h1 h2).trans_eq (by rw [← add_div]; norm_num)

private noncomputable def pairWeight (k : ℕ) (z s : ℝ) : ℝ :=
  Real.exp (-z*s) * ((s^(2*k))⁻¹+(s^(2*k+2))⁻¹)

private theorem inner_factored (k j : ℕ) (z : ℝ) {s : ℝ} (hs : 1 < s) :
    innerTerm k z j s = pairWeight k z s * expTerm (z/s) j := by
  have h0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  unfold innerTerm expTerm eTerm pairWeight
  rw [pow_add s (2*k) j, show 2*k+j+2 = (2*k+2)+j by omega, pow_add s (2*k+2) j, div_pow]
  simp only [mul_inv]
  ring

private theorem weight_factored (k : ℕ) (L : ℝ) {s : ℝ} :
    weight k L s = (1/2)*pairWeight k ((k:ℝ)*L) s * Real.exp ((k:ℝ)*L/s) := by
  unfold weight jacobian decay
  rw [mul_pow, ← Real.exp_nat_mul, ← inv_pow, ← pow_mul]
  have hexp : (k:ℝ)*(-2*changeVar s*L) = -((k:ℝ)*L)*s + (k:ℝ)*L/s := by
    unfold changeVar
    rw [div_eq_mul_inv ((k:ℝ)*L) s]
    ring
  rw [hexp, Real.exp_add]
  have hpow : s⁻¹ ^ 2 * (s^(2*k))⁻¹ = (s^(2*k+2))⁻¹ := by
    rw [pow_add s (2*k) 2, mul_inv, inv_pow, mul_comm]
  unfold pairWeight
  linear_combination (Real.exp (-((k:ℝ)*L)*s) * Real.exp ((k:ℝ)*L/s) / 2) * hpow

private theorem inner_equals (k : ℕ) (L : ℝ) {s : ℝ} (hs : 1 < s) :
    weight k L s = (1/2) * ∑' j, innerTerm k ((k:ℝ)*L) j s := by
  simp_rw [inner_factored k _ _ hs, tsum_mul_left, exp_series]
  rw [weight_factored k L]
  ring

private theorem coefficient_value {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    (∫ s in Ioi (1:ℝ), weight k L s) = coefficient k L := by
  let z := (k:ℝ)*L
  have hz : 0 ≤ z := by dsimp [z]; positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => inner_equals k L hs), integral_const_mul,
    ← integral_tsum_of_summable_integral_norm (inner_integrable hk hz) (inner_norm_summable hk hz)]
  unfold coefficient
  simp_rw [inner_integral hk hz]
  rfl


private theorem inverse_square_tail (N : ℕ) (hN : 0 < N) :
    (∑' (n : ℕ), 1/((n:ℝ)+N+1)^2) ≤ 1/(N:ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  let f := fun x : ℝ => (x^2)⁻¹
  have ha : AntitoneOn f (Ici (N:ℝ)) := by
    intro x hx y _ hxy
    have h0 := hN0.trans_le hx
    exact inv_anti₀ (pow_pos h0 2) (pow_le_pow_left₀ h0.le hxy 2)
  have he (x : ℝ) (hx : x ∈ Ioi (N:ℝ)) : f x = x^(-2:ℝ) := by
    dsimp [f]
    rw [Real.rpow_neg (hN0.trans hx).le, show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]
  have hfi : IntegrableOn f (Ioi (N:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hN0).congr_fun
      (fun x hx => (he x hx).symm) measurableSet_Ioi
  have hb (x : ℝ) (_ : x ∈ Ioi (N:ℝ)) : 0 ≤ f x := by dsimp [f]; positivity
  have h := ha.tsum_comp_add_le_integral N hfi hb
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hN0] at h
  norm_num [Real.rpow_neg_one] at h
  simpa only [f, Nat.cast_add, Nat.cast_one, one_div] using h

private theorem abs_spectral (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    |spectralTerm φ L n| ≤ 1/((n:ℝ)+1)^2 := by
  have hk : 0 < n+1 := by omega
  obtain ⟨hl, hu⟩ := weight_integral_bounds hk hL
  rw [coefficient_value hk hL] at hl hu
  rw [Nat.cast_add, Nat.cast_one] at hu
  change |(phasePower φ n).re * coefficient (n+1) L| ≤ _
  rw [abs_mul, abs_of_nonneg hl]
  have hr := Complex.abs_re_le_norm (phasePower φ n)
  rw [norm_phasePower] at hr
  calc
    _ ≤ (1/((n:ℝ)+1))*(1/((n:ℝ)+1)) := mul_le_mul hr hu hl (by positivity)
    _ = _ := by rw [← pow_two, one_div_pow]

private theorem outer_sum (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    energy φ L = (∑' n, spectralTerm φ L n)/Real.pi := by
  rw [(outer_expansion φ hL).2]
  congr 1
  apply tsum_congr
  intro n
  rw [coefficient_value (show 0 < n+1 by omega) hL]
  rfl

private theorem truncation_bound (φ : ℝ) {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N) :
    |energy φ L - truncation φ L N| ≤ 1/(Real.pi*N) := by
  have hsum : Summable (spectralTerm φ L) := inv_sq_summable.of_norm_bounded
    (fun n => by simpa only [Real.norm_eq_abs] using abs_spectral φ hL n)
  have hadd := hsum.sum_add_tsum_nat_add N
  rw [outer_sum φ hL, truncation, ← sub_div, abs_div, abs_of_pos Real.pi_pos, ← hadd, add_sub_cancel_left]
  have hS : Summable (fun n : ℕ => 1/((n:ℝ)+N+1)^2) := by
    simpa only [Nat.cast_add] using (summable_nat_add_iff N).2 inv_sq_summable
  have hct := ((summable_nat_add_iff N).2 hsum).abs.tsum_le_tsum
      (fun n => by simpa only [Nat.cast_add] using abs_spectral φ hL (n+N)) hS
  have hb : |∑' n, spectralTerm φ L (n+N)| ≤ 1/(N:ℝ) := by
    have ha := norm_tsum_le_tsum_norm (f := fun n => spectralTerm φ L (n+N))
      (((summable_nat_add_iff N).2 hsum).norm)
    simp only [Real.norm_eq_abs] at ha
    exact ha.trans (hct.trans (inverse_square_tail N hN))
  calc
    _ ≤ (1/(N:ℝ))/Real.pi := div_le_div_of_nonneg_right hb Real.pi_pos.le
    _ = _ := by rw [div_div, mul_comm]


private theorem expIntegral_decay {m : ℕ} (hm : 1 < m) {z : ℝ} (hz : 0 ≤ z) :
    expIntegral m z ≤ Real.exp (-z) * (1/((m:ℝ)-1)) := by
  have h := setIntegral_mono_on (eTerm_integrable hm hz) ((inv_pow_integrable m hm).const_mul (Real.exp (-z)))
    measurableSet_Ioi (fun s hs => by
      change Real.exp (-z*s)*(s^m)⁻¹ ≤ Real.exp (-z)*(s^m)⁻¹
      have hs' : (1:ℝ) < s := hs
      have h0 := zero_lt_one.trans hs'
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hs'.le)])
  rw [integral_const_mul, inv_pow_integral m hm] at h
  exact h

private theorem expTerm_step {z : ℝ} (n : ℕ) : expTerm z (n+1) = expTerm z n * (z/(n+1)) := by
  unfold expTerm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private theorem geometric_exp_tail {z : ℝ} (hz : 0 ≤ z) {J : ℕ} (hJ : z < (J:ℝ)+1) :
    (∑' j, expTerm z (j+J)) ≤ expTerm z J / (1-z/(J+1)) := by
  let q := z/((J:ℝ)+1)
  have hq0 : 0 ≤ q := div_nonneg hz (by positivity)
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 hJ
  have hd (j : ℕ) : expTerm z (j+J) ≤ expTerm z J * q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hratio : z/((↑(j+J):ℝ)+1) ≤ q := by
        apply div_le_div_of_nonneg_left hz (by positivity)
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) j]
      calc
        expTerm z (j+1+J) = expTerm z (j+J) * (z/((↑(j+J):ℝ)+1)) := by
          rw [show j+1+J = j+J+1 by omega, expTerm_step]
        _ ≤ (expTerm z J * q^j) * q :=
          mul_le_mul ih hratio (by positivity) (mul_nonneg (expTerm_nonneg hz _) (pow_nonneg hq0 _))
        _ = _ := by rw [pow_succ]; ring
  have hs := (summable_nat_add_iff J).2 (Real.summable_pow_div_factorial z)
  have hm := (summable_geometric_of_lt_one hq0 hq1).mul_left (expTerm z J)
  have h := Summable.tsum_le_tsum hd hs hm
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, ← div_eq_mul_inv] at h
  exact h

private theorem coefficient_truncation {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) {J : ℕ}
    (hJ : (k:ℝ)*L < (J:ℝ)+1) :
    coefficientTruncation k L J ≤ coefficient k L ∧
      coefficient k L ≤ coefficientTruncation k L J + coefficientError k L J := by
  let z := (k:ℝ)*L
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm (p : ℕ) (hp : 2*k ≤ p) : expIntegral p z ≤ Real.exp (-z)/(k:ℝ) := by
    have hb : (k:ℝ) ≤ (p:ℝ)-1 := by
      have h : 2*(k:ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hb) (Real.exp_nonneg (-z))
    exact (expIntegral_decay (show 1 < p by omega) hz).trans (by simpa [div_eq_mul_inv] using h)
  let M := 2*(Real.exp (-z)/(k:ℝ))
  have hl (j : ℕ) : 0 ≤ coefficientSummand k L j :=
    mul_nonneg (expTerm_nonneg hz _) (add_nonneg (expIntegral_bounds (show 1 < 2*k+j by omega) hz).1
      (expIntegral_bounds (show 1 < 2*k+j+2 by omega) hz).1)
  have hb (j : ℕ) : coefficientSummand k L j ≤ M*expTerm z j := by
    change expTerm z j * (expIntegral (2*k+j) z + expIntegral (2*k+j+2) z) ≤ _
    rw [mul_comm M]
    apply mul_le_mul_of_nonneg_left _ (expTerm_nonneg hz j)
    exact (add_le_add (hm (2*k+j) (by omega)) (hm (2*k+j+2) (by omega))).trans_eq (by ring)
  have hs : Summable (coefficientSummand k L) :=
    ((Real.summable_pow_div_factorial z).mul_left M).of_nonneg_of_le hl hb
  have ht := ((summable_nat_add_iff J).2 hs).tsum_le_tsum (fun j => hb (j+J))
    (((summable_nat_add_iff J).2 (Real.summable_pow_div_factorial z)).mul_left M)
  rw [tsum_mul_left] at ht
  have htail0 : 0 ≤ ∑' j, coefficientSummand k L (j+J) := tsum_nonneg fun j => hl _
  have htail := ht.trans (mul_le_mul_of_nonneg_left (geometric_exp_tail hz hJ) (by dsimp [M]; positivity))
  change (1/2) * (∑ j ∈ Finset.range J, coefficientSummand k L j) ≤ (1/2) * (∑' j, coefficientSummand k L j) ∧
    (1/2) * (∑' j, coefficientSummand k L j) ≤ (1/2) * (∑ j ∈ Finset.range J, coefficientSummand k L j) +
      Real.exp (-z)/(k:ℝ) * (expTerm z J) / (1-z/(J+1))
  rw [← hs.sum_add_tsum_nat_add J]
  constructor
  · linarith
  · have hnorm : (1/2)* (M * (expTerm z J/(1-z/(J+1)))) =
        Real.exp (-z)/(k:ℝ)*expTerm z J/(1-z/(J+1)) := by dsimp [M]; ring
    have hh := mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 1/2)
    rw [hnorm] at hh
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_476907.main := by
  intro φ L hL _hφ _hφ'
  exact ⟨(outer_expansion φ hL.le).1,
    inv_sq_summable.of_norm_bounded (fun n => by simpa only [Real.norm_eq_abs] using abs_spectral φ hL.le n),
    outer_sum φ hL.le, fun _ hN => truncation_bound φ hL.le hN,
    fun _ _ hk hJ => coefficient_truncation hk hL.le hJ⟩
