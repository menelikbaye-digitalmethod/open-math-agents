import OMAStatements.S_mo_190533
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
open OMA.S_mo_190533

noncomputable section

private theorem event_diff_le_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set ℝ) : |μ.real s - ν.real s| ≤ 1 := by
  have hμ : μ.real s ≤ 1 := measureReal_le_one
  have hν : ν.real s ≤ 1 := measureReal_le_one
  have hμ₀ : 0 ≤ μ.real s := ENNReal.toReal_nonneg
  have hν₀ : 0 ≤ ν.real s := ENNReal.toReal_nonneg
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem dirac_separation (x : ℝ) (hx : x ≠ 0) :
    eventTV (Measure.dirac x) (Measure.dirac 0) = 1 := by
  classical
  have hB : BddAbove (range (fun s : {A : Set ℝ // MeasurableSet A} =>
      |(Measure.dirac x).real s.1 - (Measure.dirac 0).real s.1|)) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact event_diff_le_one _ _ s.1⟩
  unfold eventTV
  apply le_antisymm
  · exact ciSup_le fun s => event_diff_le_one _ _ s.1
  · have h := le_ciSup hB ⟨{0}, measurableSet_singleton 0⟩
    simpa [Measure.real, Measure.dirac_apply', measurableSet_singleton, hx] using h

private theorem contraction_composition (s t x : ℝ) :
    contraction s (contraction t x) = contraction (s + t) x := by
  unfold contraction
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem contraction_derivative (t x : ℝ) :
    HasDerivAt (fun s => contraction s x) (-contraction t x) t := by
  have h := (hasDerivAt_neg' (x := t)).exp.mul_const x
  simpa only [contraction, mul_neg, mul_one, neg_mul] using h

private theorem contraction_dirac (t x : ℝ) :
    (Measure.dirac x).map (contraction t) = Measure.dirac (contraction t x) := by
  exact Measure.map_dirac' (by unfold contraction; fun_prop) x

private theorem contraction_unique_invariant (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.map (contraction 1) = μ ↔ μ = Measure.dirac 0 := by
  constructor
  · intro h
    let f (x : ℝ) := Real.exp (-|x|)
    let g (x : ℝ) := f (contraction 1 x)
    have hf : Measurable f := by unfold f; fun_prop
    have hg : Measurable g := by unfold g contraction f; fun_prop
    have hfI : Integrable f μ := by
      refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (abs_nonneg _)
    have hgI : Integrable g μ := by
      refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [g, f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (abs_nonneg _)
    have hfEq : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
      conv_lhs => rw [← h]
      exact integral_map_of_stronglyMeasurable (by unfold contraction; fun_prop) hf.stronglyMeasurable
    have hCon : ∀ x : ℝ, |contraction 1 x| = Real.exp (-1) * |x| := by
      intro x
      rw [contraction, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hNonneg : ∀ x, 0 ≤ g x - f x := by
      intro x
      apply sub_nonneg.mpr
      unfold f g
      rw [Real.exp_le_exp, hCon]
      linarith [mul_le_mul_of_nonneg_right he.le (abs_nonneg x)]
    have hZero : (∫ x, g x - f x ∂μ) = 0 := by
      rw [integral_sub hgI hfI, hfEq, sub_self]
    have hEq : (fun x => g x - f x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hNonneg (hgI.sub hfI)).1 hZero
    have hX : (id : ℝ → ℝ) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hEq] with x hx
      change x = 0
      by_contra hxn
      have hAbs : 0 < |x| := abs_pos.mpr hxn
      have hPos : f x < g x := by
        unfold f g
        rw [Real.exp_lt_exp, hCon]
        linarith [mul_lt_mul_of_pos_right he hAbs]
      exact (sub_pos.mpr hPos).ne' hx
    calc
      μ = μ.map id := Measure.map_id.symm
      _ = μ.map (fun _ => 0) := Measure.map_congr hX
      _ = Measure.dirac 0 := by rw [Measure.map_const, measure_univ, one_smul]
  · intro h
    rw [h, contraction_dirac, contraction, mul_zero]

private theorem contraction_never_mixes (x : ℝ) (hx : x ≠ 0) (t : ℝ) :
    eventTV ((Measure.dirac x).map (contraction t)) (Measure.dirac 0) = 1 := by
  rw [contraction_dirac]
  exact dirac_separation _ (mul_ne_zero (Real.exp_pos _).ne' hx)

private theorem gaussian_event_real (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (s : Set ℝ) :
    (gaussianReal m v).real s = ∫ x in s, gaussianPDFReal m v x := by
  rw [Measure.real, gaussianReal_apply_eq_integral m hv s]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))

private theorem gaussian_event_l1 (m n : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    eventTV (gaussianReal m v) (gaussianReal n w) ≤
      (∫ x, |gaussianPDFReal m v x - gaussianPDFReal n w x|) / 2 := by
  let f := fun x => gaussianPDFReal m v x - gaussianPDFReal n w x
  have hf : Integrable f := (integrable_gaussianPDFReal m v).sub (integrable_gaussianPDFReal n w)
  have hZero : (∫ x, f x) = 0 := by
    unfold f
    rw [integral_sub (integrable_gaussianPDFReal m v) (integrable_gaussianPDFReal n w),
      integral_gaussianPDFReal_eq_one m hv, integral_gaussianPDFReal_eq_one n hw, sub_self]
  unfold eventTV
  apply ciSup_le
  rintro ⟨s, hs⟩
  rw [gaussian_event_real m v hv s, gaussian_event_real n w hw s,
    ← integral_sub (integrable_gaussianPDFReal m v).restrict (integrable_gaussianPDFReal n w).restrict]
  change |∫ x in s, f x| ≤ (∫ x, |f x|) / 2
  have hSplit := integral_add_compl hs hf
  have hSplitAbs := integral_add_compl hs hf.abs
  have hP : |∫ x in s, f x| ≤ ∫ x in s, |f x| := abs_integral_le_integral_abs
  have hQ : |∫ x in sᶜ, f x| ≤ ∫ x in sᶜ, |f x| := abs_integral_le_integral_abs
  have hEq : (∫ x in sᶜ, f x) = -(∫ x in s, f x) := by linarith
  rw [hEq, abs_neg] at hQ
  linarith

private theorem l1_affinity_bound (p q : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hpI : Integrable p) (hqI : Integrable q) (hpMass : (∫ x, p x) = 1)
    (hqMass : (∫ x, q x) = 1) :
    (∫ x, |p x - q x|) / 2 ≤ Real.sqrt (1 - affinity p q ^ 2) := by
  let a := fun x => Real.sqrt (p x)
  let b := fun x => Real.sqrt (q x)
  have ha (x : ℝ) : a x ^ 2 = p x := Real.sq_sqrt (hp x)
  have hb (x : ℝ) : b x ^ 2 = q x := Real.sq_sqrt (hq x)
  have haM : AEStronglyMeasurable a volume := Real.continuous_sqrt.comp_aestronglyMeasurable hpI.1
  have hbM : AEStronglyMeasurable b volume := Real.continuous_sqrt.comp_aestronglyMeasurable hqI.1
  have haLp : MemLp a 2 volume := (memLp_two_iff_integrable_sq haM).2 (by simpa only [ha] using hpI)
  have hbLp : MemLp b 2 volume := (memLp_two_iff_integrable_sq hbM).2 (by simpa only [hb] using hqI)
  have hProduct : Integrable (fun x => a x * b x) := haLp.integrable_mul hbLp
  let sub := fun x => a x - b x
  let add := fun x => a x + b x
  have hSub : MemLp sub 2 volume := haLp.sub hbLp
  have hAdd : MemLp add 2 volume := haLp.add hbLp
  have hCauchy := integral_mul_norm_le_Lp_mul_Lq (μ := volume)
    (p := 2) (q := 2)
    (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2)
    (by simpa using hSub) (by simpa using hAdd)
  have hSubSq : (∫ x, |sub x| ^ 2) = 2 - 2 * affinity p q := by
    calc
      _ = ∫ x, (p x + q x) - 2 * (a x * b x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [sq_abs, ← ha, ← hb]
        unfold sub
        ring
      _ = _ := by
        change (∫ x, (p + q) x - 2 * (a x * b x)) = _
        rw [integral_sub (hpI.add hqI) (hProduct.const_mul 2)]
        simp only [Pi.add_apply]
        rw [integral_add hpI hqI, integral_const_mul, hpMass, hqMass]
        norm_num [affinity, a, b]
  have hAddSq : (∫ x, |add x| ^ 2) = 2 + 2 * affinity p q := by
    calc
      _ = ∫ x, (p x + q x) + 2 * (a x * b x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [sq_abs, ← ha, ← hb]
        unfold add
        ring
      _ = _ := by
        change (∫ x, (p + q) x + 2 * (a x * b x)) = _
        rw [integral_add (hpI.add hqI) (hProduct.const_mul 2)]
        simp only [Pi.add_apply]
        rw [integral_add hpI hqI, integral_const_mul, hpMass, hqMass]
        norm_num [affinity, a, b]
  have hL1 : (∫ x, ‖sub x‖ * ‖add x‖) = ∫ x, |p x - q x| := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, ← ha, ← hb]
    congr 1
    unfold sub add
    ring
  have hL2 : (∫ x, ‖sub x‖ ^ (2 : ℝ)) = 2 - 2 * affinity p q := by
    simpa only [Real.norm_eq_abs, Real.rpow_two] using hSubSq
  have hR2 : (∫ x, ‖add x‖ ^ (2 : ℝ)) = 2 + 2 * affinity p q := by
    simpa only [Real.norm_eq_abs, Real.rpow_two] using hAddSq
  have hSub0 : 0 ≤ 2 - 2 * affinity p q := by
    rw [← hSubSq]
    exact integral_nonneg fun _ => sq_nonneg _
  have hAdd0 : 0 ≤ 2 + 2 * affinity p q := by
    rw [← hAddSq]
    exact integral_nonneg fun _ => sq_nonneg _
  have hFactor : Real.sqrt (2 - 2 * affinity p q) * Real.sqrt (2 + 2 * affinity p q) =
      2 * Real.sqrt (1 - affinity p q ^ 2) := by
    rw [← Real.sqrt_mul hSub0, show (2 - 2 * affinity p q) * (2 + 2 * affinity p q) =
      4 * (1 - affinity p q ^ 2) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    have h4 : Real.sqrt 4 = (2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  have hExplicit :
      (∫ x, |p x - q x|) ≤ Real.sqrt (2 - 2 * affinity p q) *
        Real.sqrt (2 + 2 * affinity p q) := by
    rw [← hL1, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← hL2, ← hR2]
    exact hCauchy
  rw [hFactor] at hExplicit
  linarith

private theorem gaussian_tv_affinity (m n : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    eventTV (gaussianReal m v) (gaussianReal n w) ≤
      Real.sqrt (1 - affinity (gaussianPDFReal m v) (gaussianPDFReal n w) ^ 2) :=
  (gaussian_event_l1 m n v w hv hw).trans
    (l1_affinity_bound _ _ (gaussianPDFReal_nonneg _ _) (gaussianPDFReal_nonneg _ _)
      (integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _)
      (integral_gaussianPDFReal_eq_one _ hv) (integral_gaussianPDFReal_eq_one _ hw))

private theorem gaussian_affinity_squared (m n : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    affinity (gaussianPDFReal m v) (gaussianPDFReal n w) ^ 2 =
      gaussianAffinitySquared m n v w := by
  let u : ℝ≥0 := 2 * v * w / (v + w)
  let μ := (m * (w : ℝ) + n * (v : ℝ)) / ((v : ℝ) + (w : ℝ))
  have hvR : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hwR : 0 < (w : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hw
  have hu : 0 < (u : ℝ) := by simp only [u, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat]; positivity
  have huNe : u ≠ 0 := by exact_mod_cast hu.ne'
  have hSum : 0 < (v : ℝ) + (w : ℝ) := add_pos hvR hwR
  have hπ : 0 < 2 * Real.pi := by positivity
  let s := Real.sqrt ((v : ℝ) * (w : ℝ))
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hvR hwR)
  have hsSq : s ^ 2 = (v : ℝ) * (w : ℝ) := Real.sq_sqrt (mul_nonneg hvR.le hwR.le)
  let c := gaussianAffinitySquared m n v w
  have hc : 0 ≤ c := by
    unfold c gaussianAffinitySquared
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs.le) hSum.le) (Real.exp_pos _).le
  let C (r : ℝ) := 1 / Real.sqrt (2 * Real.pi * r)
  let E (m r z : ℝ) := -(z - m) ^ 2 / (2 * r)
  have hPDF (m : ℝ) (r : ℝ≥0) (z : ℝ) : gaussianPDFReal m r z = C r * Real.exp (E m r z) := by
    simp only [gaussianPDFReal, C, E, one_div]
  have hExp (z : ℝ) :
      E m v z + E n w z =
        -(m - n) ^ 2 / (2 * ((v : ℝ) + (w : ℝ))) + (E μ u z + E μ u z) := by
    simp only [E, μ, u, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat]
    field_simp [hvR.ne', hwR.ne', hSum.ne']
    ring
  have hSqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) * Real.sqrt (2 * Real.pi * (w : ℝ)) =
      2 * Real.pi * s := by
    rw [Real.sqrt_mul hπ.le, Real.sqrt_mul hπ.le]
    calc
      _ = Real.sqrt (2 * Real.pi) ^ 2 * (Real.sqrt (v : ℝ) * Real.sqrt (w : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt hπ.le, ← Real.sqrt_mul hvR.le]
  have hUCoeff : (u : ℝ) / s = 2 * s / ((v : ℝ) + (w : ℝ)) := by
    simp only [u, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat]
    rw [show (2 : ℝ) * (v : ℝ) * (w : ℝ) = 2 * s ^ 2 by rw [hsSq]; ring]
    field_simp [hs.ne', hSum.ne']
  have hCoeff : C v * C w = (2 * s / ((v : ℝ) + (w : ℝ))) * C u ^ 2 := by
    unfold C
    rw [one_div_mul_one_div, hSqrt, ← hUCoeff, div_pow, one_pow, Real.sq_sqrt (mul_nonneg hπ.le hu.le)]
    field_simp [hπ.ne', hs.ne', hu.ne', Real.pi_ne_zero]
  have hPoint (z : ℝ) :
      Real.sqrt (gaussianPDFReal m v z) * Real.sqrt (gaussianPDFReal n w z) =
        Real.sqrt c * gaussianPDFReal μ u z := by
    apply (sq_eq_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (gaussianPDFReal_nonneg _ _ _))).1
    rw [mul_pow, Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _),
      Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _), mul_pow, Real.sq_sqrt hc]
    simp only [hPDF]
    calc
      _ = (C v * C w) * Real.exp (E m v z + E n w z) := by rw [Real.exp_add]; ring
      _ = _ := by
        rw [hCoeff, hExp, Real.exp_add, Real.exp_add]
        unfold c gaussianAffinitySquared s
        ring
  unfold affinity
  simp_rw [hPoint]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one μ huNe, mul_one, Real.sq_sqrt hc]

private theorem ou_initial (x : ℝ) : ouLaw x 0 = Measure.dirac x := by
  simp [ouLaw, contraction, ouVariance, gaussianReal_zero_var]

private theorem ou_variance_coe (t : ℝ) (ht : 0 ≤ t) :
    (ouVariance t : ℝ) = (1 - Real.exp (-t) ^ 2) / 2 := by
  have hr : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hr₂ := mul_le_mul hr hr (Real.exp_pos _).le zero_le_one
  exact Real.coe_toNNReal _ (by simp only [one_mul] at hr₂; rw [pow_two]; linarith)

private theorem ou_gaussian_transition (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ouStep t (gaussianReal m v) =
      gaussianReal (contraction t m) (NNReal.mk (Real.exp (-t) ^ 2) (sq_nonneg _) * v + ouVariance t) := by
  unfold ouStep contraction
  rw [gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, add_zero]

private theorem ou_invariant (t : ℝ) (ht : 0 ≤ t) : ouStep t ouInvariant = ouInvariant := by
  unfold ouInvariant
  rw [ou_gaussian_transition, contraction, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, ou_variance_coe t ht]
  ring

private theorem ou_flow (s t x : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouStep t (ouLaw x s) = ouLaw x (s + t) := by
  unfold ouLaw
  rw [ou_gaussian_transition, contraction_composition, add_comm t s]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, ou_variance_coe _ (add_nonneg hs ht),
    ou_variance_coe _ hs, ou_variance_coe _ ht, neg_add, Real.exp_add]
  ring

private theorem ou_total_variation (x t : ℝ) (ht : 0 < t) :
    eventTV (ouLaw x t) ouInvariant ≤ Real.exp (-t) * (|x| + Real.exp (-t)) := by
  let r := Real.exp (-t)
  let V := ouVariance t
  let W : ℝ≥0 := 1 / 2
  let v := (V : ℝ)
  let w := (W : ℝ)
  let s := v + w
  let m := r * x
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hrSq : r ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hr1) (show 0 < 1 + r by positivity)]
  have hv : v = (1 - r ^ 2) / 2 := ou_variance_coe _ ht.le
  have hw : w = 1 / 2 := by norm_num [w, W]
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hV : V ≠ 0 := by
    intro h
    have hv' : 0 < (V : ℝ) := hv0
    simp [h] at hv'
  have hW : W ≠ 0 := by
    intro h
    have hw' : 0 < (W : ℝ) := hw0
    simp [h] at hw'
  have hvw : v ≤ w := by nlinarith [sq_nonneg r]
  have hsHalf : (1 : ℝ) / 2 ≤ s := by unfold s; linarith
  have hs0 : 0 < s := by linarith
  let d := Real.sqrt w - Real.sqrt v
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.sqrt_le_sqrt hvw)
  have hDiff : d * (Real.sqrt w + Real.sqrt v) = r ^ 2 / 2 := by
    calc
      _ = Real.sqrt w ^ 2 - Real.sqrt v ^ 2 := by unfold d; ring
      _ = _ := by rw [Real.sq_sqrt hw0.le, Real.sq_sqrt hv0.le]; linarith
  have hD : d * Real.sqrt w ≤ r ^ 2 / 2 := by
    rw [← hDiff]
    apply mul_le_mul_of_nonneg_left _ hd
    linarith [Real.sqrt_nonneg v]
  have hDSq : d ^ 2 ≤ r ^ 4 / 2 := by
    have h := (sq_le_sq₀ (mul_nonneg hd (Real.sqrt_nonneg w)) (by positivity)).2 hD
    rw [mul_pow, Real.sq_sqrt hw0.le, hw] at h
    nlinarith
  let c := 2 * Real.sqrt (v * w) / s
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hcId : 1 - c = d ^ 2 / s := by
    have hSq : d ^ 2 = s - 2 * Real.sqrt (v * w) := by
      unfold d s
      rw [Real.sqrt_mul hv0.le]
      calc
        _ = Real.sqrt v ^ 2 + Real.sqrt w ^ 2 - 2 * (Real.sqrt v * Real.sqrt w) := by ring
        _ = _ := by rw [Real.sq_sqrt hv0.le, Real.sq_sqrt hw0.le]
    rw [hSq, sub_div, div_self hs0.ne']
  have hc1 : c ≤ 1 := by linarith [show 0 ≤ d ^ 2 / s by positivity]
  let k := m ^ 2 / (2 * s)
  have hk0 : 0 ≤ k := by unfold k; positivity
  have hk : k ≤ m ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have hExp : 1 - Real.exp (-k) ≤ k := by linarith [Real.add_one_le_exp (-k)]
  have hExp0 : 0 ≤ 1 - Real.exp (-k) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk0))
  have hAff : gaussianAffinitySquared m 0 V W = c * Real.exp (-k) := by
    unfold gaussianAffinitySquared c k s v w
    rw [sub_zero, neg_div]
  have hVar : d ^ 2 / s ≤ r ^ 4 := (div_le_iff₀ hs0).2
    (hDSq.trans (by nlinarith [mul_le_mul_of_nonneg_right hsHalf (pow_nonneg hr0.le 4)]))
  have hAffGap : 1 - gaussianAffinitySquared m 0 V W ≤ (r ^ 2 + r * |x|) ^ 2 := by
    rw [hAff]
    calc
      _ = (1 - c) + c * (1 - Real.exp (-k)) := by ring
      _ ≤ r ^ 4 + k := add_le_add (hcId.symm ▸ hVar)
        ((mul_le_mul_of_nonneg_right hc1 hExp0).trans (by simpa only [one_mul] using hExp))
      _ ≤ r ^ 4 + m ^ 2 := add_le_add le_rfl hk
      _ ≤ _ := by
        unfold m
        rw [mul_pow, ← sq_abs x]
        nlinarith [mul_nonneg (pow_nonneg hr0.le 3) (abs_nonneg x)]
  have hTV := gaussian_tv_affinity m 0 V W hV hW
  rw [gaussian_affinity_squared m 0 V W hV hW] at hTV
  change eventTV (gaussianReal m V) (gaussianReal 0 W) ≤ r * (|x| + r)
  apply hTV.trans
  calc
    _ ≤ Real.sqrt ((r ^ 2 + r * |x|) ^ 2) := Real.sqrt_le_sqrt hAffGap
    _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

private theorem supremum_tv_le_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    eventTV μ ν ≤ 1 :=
  ciSup_le fun s => event_diff_le_one μ ν s.1

private theorem measurable_gap_le_tv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set ℝ) (hs : MeasurableSet s) : μ.real s - ν.real s ≤ eventTV μ ν := by
  have hB : BddAbove (range (fun s : {A : Set ℝ // MeasurableSet A} =>
      |μ.real s.1 - ν.real s.1|)) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact event_diff_le_one _ _ s.1⟩
  exact (le_abs_self _).trans (le_ciSup hB ⟨s, hs⟩)

private theorem tendsto_real_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (S : ℕ → Set ℝ)
    (hMeas : ∀ n, MeasurableSet (S n)) (hAnti : Antitone S) (hEmpty : ⋂ n, S n = ∅) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hMeas n).nullMeasurableSet)
    hAnti ⟨0, measure_ne_top _ _⟩
  simp only [hEmpty, measure_empty] at h
  have hReal := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp h
  change Tendsto (fun n => (μ (S n)).toReal) atTop (𝓝 ((0 : ℝ≥0∞).toReal)) at hReal
  simpa only [Measure.real, ENNReal.toReal_zero] using hReal

private theorem ou_right_tail :
    Tendsto (fun n : ℕ => ouInvariant.real (Ioi (n : ℝ))) atTop (𝓝 0) := by
  have hInvariantProb : IsProbabilityMeasure ouInvariant := by unfold ouInvariant; infer_instance
  apply tendsto_real_tail ouInvariant (fun n : ℕ => Ioi (n : ℝ))
    (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi (by exact_mod_cast h))
  apply eq_empty_iff_forall_notMem.2
  intro x hx
  obtain ⟨k, hk⟩ := exists_nat_gt x
  exact (not_lt_of_ge hk.le) (mem_iInter.1 hx k)

private theorem centered_left_tail (v : ℝ≥0) :
    Tendsto (fun n : ℕ => (gaussianReal 0 v).real (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
  apply tendsto_real_tail (gaussianReal 0 v) (fun n : ℕ => Iic (-(n : ℝ)))
    (fun _ => measurableSet_Iic)
    (fun _ _ h => Iic_subset_Iic.mpr (neg_le_neg (by exact_mod_cast h)))
  apply eq_empty_iff_forall_notMem.2
  intro x hx
  obtain ⟨k, hk⟩ := exists_nat_gt (-x)
  have hxk : x ≤ -(k : ℝ) := mem_iInter.1 hx k
  linarith

private theorem ou_no_uniform_tv (t : ℝ) : (⨆ x : ℝ, eventTV (ouLaw x t) ouInvariant) = 1 := by
  let v := ouVariance t
  let r := Real.exp (-t)
  have hInvariantProb : IsProbabilityMeasure ouInvariant := by unfold ouInvariant; infer_instance
  have hUB (x : ℝ) : eventTV (ouLaw x t) ouInvariant ≤ 1 := by
    have hLawProb : IsProbabilityMeasure (ouLaw x t) := by unfold ouLaw; infer_instance
    exact supremum_tv_le_one _ _
  have hBdd : BddAbove (range (fun x => eventTV (ouLaw x t) ouInvariant)) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact hUB x⟩
  have hLimits : Tendsto (fun n : ℕ =>
      1 - (gaussianReal 0 v).real (Iic (-(n : ℝ))) - ouInvariant.real (Ioi (n : ℝ))) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (centered_left_tail v)).sub ou_right_tail
  apply le_antisymm (ciSup_le hUB)
  apply le_of_tendsto hLimits
  refine Eventually.of_forall fun n => ?_
  let x : ℝ := 2 * n / r
  have hx : contraction t x = 2 * n := by
    unfold x contraction
    change r * (2 * (n : ℝ) / r) = _
    field_simp [show r ≠ 0 from (Real.exp_pos _).ne']
  have hLawProb : IsProbabilityMeasure (ouLaw x t) := by unfold ouLaw; infer_instance
  have hMap : (gaussianReal 0 v).map (fun z : ℝ => z + 2 * (n : ℝ)) = gaussianReal (2 * n) v := by
    simpa only [zero_add] using gaussianReal_map_add_const (μ := 0) (v := v) (2 * (n : ℝ))
  have hLeft : (ouLaw x t).real (Iic (n : ℝ)) = (gaussianReal 0 v).real (Iic (-(n : ℝ))) := by
    unfold ouLaw
    change (gaussianReal (contraction t x) v).real _ = _
    rw [hx, ← hMap]
    simp only [Measure.real]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext y
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro hy <;> linarith
  have hComp := measureReal_add_measureReal_compl (μ := ouLaw x t) (s := Iic (n : ℝ))
    measurableSet_Iic
  rw [hLeft, compl_Iic, probReal_univ] at hComp
  have hGap := measurable_gap_le_tv (ouLaw x t) ouInvariant (Ioi (n : ℝ)) measurableSet_Ioi
  have hEvent : 1 - (gaussianReal 0 v).real (Iic (-(n : ℝ))) - ouInvariant.real (Ioi (n : ℝ)) ≤
      eventTV (ouLaw x t) ouInvariant := by linarith
  exact hEvent.trans (le_ciSup hBdd x)

private theorem ou_pointwise_limit (x : ℝ) :
    Tendsto (fun t : ℝ => eventTV (ouLaw x t) ouInvariant) atTop (𝓝 0) := by
  have hInvariantProb : IsProbabilityMeasure ouInvariant := by unfold ouInvariant; infer_instance
  have hB : Tendsto (fun t : ℝ => Real.exp (-t) * (|x| + Real.exp (-t))) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.mul
        ((tendsto_const_nhds (x := |x|)).add Real.tendsto_exp_neg_atTop_nhds_zero)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
  · refine Eventually.of_forall fun t => ?_
    have hLawProb : IsProbabilityMeasure (ouLaw x t) := by unfold ouLaw; infer_instance
    have hGap := measurable_gap_le_tv (ouLaw x t) ouInvariant ∅ MeasurableSet.empty
    simpa only [measureReal_empty, sub_self] using hGap
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ou_total_variation x t ht

theorem OMA.solution : type_of% @OMA.S_mo_190533.main := by
  refine ⟨ou_initial, ou_flow, ou_invariant, ?_, ou_total_variation, ou_pointwise_limit,
    fun t _ => ou_no_uniform_tv t, contraction_derivative, @contraction_unique_invariant,
    fun x hx t _ => contraction_never_mixes x hx t⟩
  intro m n v w hv hw
  have h := gaussian_affinity_squared m n v w hv hw
  refine ⟨h, ?_⟩
  rw [← h]
  exact gaussian_tv_affinity m n v w hv hw

end
