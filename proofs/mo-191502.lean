import OMAStatements.S_mo_191502

/-! A bounded transform of normalized Brownian increments has constant positive expectation.
A difference of two finite-variation paths forces its sample average to vanish. -/

open OMA.S_mo_191502

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace MO191502
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ}

noncomputable def moment (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (n : ℝ≥0)^2

noncomputable def step (X : ℝ≥0 → ℝ) (n i : ℕ) : ℝ := X (moment n (i+1)) - X (moment n i)

def clip (x : ℝ) : ℝ := min 1 |x|

noncomputable def sample (X : ℝ≥0 → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n^2), clip ((n:ℝ) * step X n i)) / (n:ℝ)^2

lemma step_law (h : IsPreBrownianReal B P) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    HasLaw (fun w => (n:ℝ) * step (fun t => B t w) n i) (gaussianReal 0 1) P := by
  have hstep := gaussianReal_const_mul (h.hasLaw_sub (moment n (i+1)) (moment n i)) (n:ℝ)
  suffices hvar : (NNReal.mk ((n:ℝ)^2) (sq_nonneg _)) *
      nndist ((moment n (i+1) : ℝ≥0) : ℝ) ((moment n i : ℝ≥0) : ℝ) = 1 by
    simpa [step, hvar] using hstep
  apply NNReal.eq
  simp only [NNReal.coe_mul, coe_nndist, Real.dist_eq, moment, NNReal.coe_div,
    NNReal.coe_pow, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_one]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mk, NNReal.coe_natCast]
  rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  field_simp

lemma variation_budget (X : ℝ≥0 → ℝ) (h : BoundedVariationOn X (Icc 0 1)) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range (n^2), |step X n i| ≤ (eVariationOn X (Icc 0 1)).toReal := by
  have hm : Monotone (moment n) := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  have hmem : ∀ i ≤ n^2, moment n i ∈ Icc 0 1 := by
    intro i hi
    refine ⟨zero_le, ?_⟩
    rw [moment, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hi
  have he := eVariationOn.sum_le_of_monotoneOn_Iic (f:=X) (hm.monotoneOn _) hmem
  have hr := ENNReal.toReal_mono h he
  rw [ENNReal.toReal_sum (fun i _ => edist_ne_top _ _)] at hr
  simpa [edist_dist, Real.dist_eq, step] using hr


lemma clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min zero_le_one (abs_nonneg _)
lemma clip_le_one (x : ℝ) : clip x ≤ 1 := min_le_left _ _
lemma clip_cont : Continuous clip := continuous_const.min continuous_abs
lemma clip_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable clip μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' clip_cont.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg _)]
    exact clip_le_one x

lemma clip_integral_pos : 0 < ∫ x, clip x ∂gaussianReal 0 1 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply (integral_pos_iff_support_of_nonneg (fun x => clip_nonneg x) (clip_integrable _)).2
  have hs : Function.support clip = ({0}:Set ℝ)ᶜ := by
    ext x
    simp only [Function.mem_support, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hx : x = 0
    · simp [hx, clip]
    · exact iff_of_true (ne_of_gt (lt_min zero_lt_one (abs_pos.mpr hx))) hx
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton _)]
  simp

lemma term_int [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) {n : ℕ} (hn : 0<n) (i : ℕ) :
    Integrable (fun w => clip ((n:ℝ) * step (fun t => B t w) n i)) P := by
  have hL := step_law h hn i
  apply (integrable_const (μ:=P) (1:ℝ)).mono' (clip_cont.measurable.comp_aemeasurable hL.aemeasurable).aestronglyMeasurable
  exact ae_of_all _ fun w => by simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (clip_nonneg _)]; exact clip_le_one _

lemma sample_integral [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) {n : ℕ} (hn : 0<n) :
    (∫ w, sample (fun t => B t w) n ∂P) = ∫ x, clip x ∂gaussianReal 0 1 := by
  simp only [sample, integral_div, integral_finsetSum _ (fun i _ => term_int h hn i)]
  have eqi (i : ℕ) : (∫ w, clip ((n:ℝ) * step (fun t => B t w) n i) ∂P) =
      ∫ x, clip x ∂gaussianReal 0 1 :=
    (step_law h hn i).integral_comp clip_cont.aestronglyMeasurable
  simp [eqi, hn.ne']


lemma sample_nn (X : ℝ≥0 → ℝ) (n : ℕ) : 0 ≤ sample X n := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => clip_nonneg _) (sq_nonneg _)

lemma sample_small (X : ℝ≥0 → ℝ) (n : ℕ) : sample X n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sample]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).2
  calc
    _ ≤ ∑ _i ∈ Finset.range (n^2), (1:ℝ) := Finset.sum_le_sum fun _ _ => clip_le_one _
    _ = _ := by simp

lemma sample_bound (U V : ℝ≥0 → ℝ) (hU : BoundedVariationOn U (Icc 0 1))
    (hV : BoundedVariationOn V (Icc 0 1)) {n : ℕ} (hn : 0 < n) :
    sample (fun t => U t - V t) n ≤
      ((eVariationOn U (Icc 0 1)).toReal + (eVariationOn V (Icc 0 1)).toReal) / n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have term (i : ℕ) : clip ((n:ℝ) * step (fun t => U t - V t) n i) ≤
      (n:ℝ) * (|step U n i| + |step V n i|) := by
    calc
      _ ≤ |(n:ℝ) * step (fun t => U t - V t) n i| := min_le_right _ _
      _ = (n:ℝ) * |step U n i - step V n i| := by
        rw [abs_mul, abs_of_pos hn']; congr 2; simp [step]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sub _ _) hn'.le
  have hs := Finset.sum_le_sum (s:=Finset.range (n^2)) fun i _ => term i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hb := hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add (variation_budget U hU hn) (variation_budget V hV hn)) hn'.le)
  unfold sample
  apply (div_le_iff₀ (sq_pos_of_pos hn')).2
  convert hb using 1
  field_simp

lemma sample_meas [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) (n : ℕ) :
    AEStronglyMeasurable (fun w => sample (fun t => B t w) n) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [sample] using (aestronglyMeasurable_const (μ:=P) (b:=(0:ℝ)))
  · exact ((integrable_finsetSum _ fun i _ => term_int h hn i).div_const _).aestronglyMeasurable


/-- No first coordinate can have bounded-variation remainders for both coefficients. -/
lemma no_two_slices [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (Y : ℝ≥0 → Ω → ℝ) (g : ℝ × ℝ → ℝ) :
    ¬ ((∀ᵐ w ∂P, BoundedVariationOn (fun t => g (B t w,Y t w) - B t w) (Icc 0 1)) ∧
       (∀ᵐ w ∂P, BoundedVariationOn (fun t => g (B t w,Y t w) - 2 * B t w) (Icc 0 1))) := by
  rintro ⟨h1,h2⟩
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => sample (fun t => B t w) n) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [h1,h2] with w hu hv
    let U := fun t => g (B t w,Y t w) - B t w
    let V := fun t => g (B t w,Y t w) - 2 * B t w
    have hd : (fun t => B t w) = fun t => U t - V t := by
      funext t
      dsimp [U,V]
      ring
    apply squeeze_zero' (Eventually.of_forall fun n => sample_nn _ n) _ (tendsto_const_div_atTop_nhds_zero_nat
      ((eVariationOn U (Icc 0 1)).toReal + (eVariationOn V (Icc 0 1)).toReal))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hd]
    exact sample_bound U V hu hv hn
  have hci := tendsto_integral_of_dominated_convergence (μ:=P) (f:=fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (sample_meas hB) (integrable_const 1)
    (fun n => ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sample_nn _ _)]; exact sample_small _ _) hlim
  have hconst : Tendsto (fun n : ℕ => ∫ w, sample (fun t => B t w) n ∂P)
      atTop (𝓝 (∫ x, clip x ∂gaussianReal 0 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sample_integral hB hn).symm
  have heq := tendsto_nhds_unique hconst hci
  simp only [integral_zero] at heq
  exact (ne_of_gt clip_integral_pos) heq


noncomputable def fairLift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Measure (Ω × Bool) :=
  (2 : ℝ≥0)⁻¹ • (P.map (fun w => (w,false)) + P.map (fun w => (w,true)))



theorem witness [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P) (Y : ℝ≥0 → Ω → ℝ) :
    ¬ ∃ f : ℝ × ℝ → ℝ × ℝ, ∀ᵐ u ∂fairLift P, BoundedVariationOn
      (fun t => f (B t u.1, Y t u.1) - volatility u.2 • (B t u.1, Y t u.1)) (Icc 0 1) := by
  rintro ⟨f,hf⟩
  rw [fairLift, Measure.ae_smul_measure_iff (by norm_num), ae_add_measure_iff] at hf
  have h0 := ae_of_ae_map (f:=fun w : Ω => (w,false)) (by fun_prop) hf.1
  have h1 := ae_of_ae_map (f:=fun w : Ω => (w,true)) (by fun_prop) hf.2
  apply no_two_slices hB Y (fun z => (f z).1)
  constructor
  · filter_upwards [h0] with w h
    simpa [volatility, Function.comp_def] using LipschitzWith.prod_fst.comp_boundedVariationOn h
  · filter_upwards [h1] with w h
    simpa [volatility, Function.comp_def] using LipschitzWith.prod_fst.comp_boundedVariationOn h




lemma fairCoin_probability : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, Measure.smul_apply, Measure.add_apply]
  exact ENNReal.inv_two_add_inv_two

lemma fairLift_eq_prod [IsProbabilityMeasure P] : fairLift P = P.prod fairCoin := by
  simp [fairLift, fairCoin, Measure.prod_smul_right, Measure.prod_add, Measure.prod_dirac]

end MO191502

theorem OMA.solution : type_of% @OMA.S_mo_191502.main := by
  intro Ω _ P _ B Y hB _ _
  rw [← MO191502.fairLift_eq_prod]
  exact MO191502.witness hB.toIsPreBrownianReal Y
