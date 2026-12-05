import OMAStatements.S_mo_344216

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace OMA.S_mo_344216_Proof

/-! ### Section 1: Lipschitz & Gaussian Exponential Integrability -/

lemma convexOn_lipschitz_of_linear_growth {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ x, |φ x| ≤ K * (1 + ‖x‖)) (x y : EuclideanSpace ℝ (Fin d)) :
    |φ x - φ y| ≤ K * ‖x - y‖ := by
  have hle : ∀ a b : EuclideanSpace ℝ (Fin d), φ a - φ b ≤ K * ‖a - b‖ := by
    intro a b
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set M := K * (1 + ‖b‖) + |φ b|
    have hM : 0 ≤ M := by positivity
    set t := max (2 : ℝ) ((M + 1) / ε)
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have ht_inv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
    set z := b + t • (a - b)
    have ha_eq : a = (1 - t⁻¹) • b + t⁻¹ • z := by
      simp only [z, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul,
        sub_smul]
      abel
    have hcv := hconv.2 (Set.mem_univ b) (Set.mem_univ z)
      (sub_nonneg.mpr ht_inv_lt.le) ht_inv_pos.le (by ring)
    rw [← ha_eq, smul_eq_mul, smul_eq_mul] at hcv
    have h1 : φ a - φ b ≤ t⁻¹ * (φ z - φ b) := by linarith
    have hz_bound : φ z - φ b ≤ M + t * (K * ‖a - b‖) := by
      have hlinz := (abs_le.mp (hlin z)).2
      have hnb : -φ b ≤ |φ b| := neg_le_abs _
      have hnorm : ‖z‖ ≤ ‖b‖ + t * ‖a - b‖ := by
        calc ‖z‖ = ‖b + t • (a - b)‖ := rfl
          _ ≤ ‖b‖ + ‖t • (a - b)‖ := norm_add_le _ _
          _ = ‖b‖ + t * ‖a - b‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      nlinarith
    have h2 : t⁻¹ * (φ z - φ b) ≤ t⁻¹ * M + K * ‖a - b‖ := by
      calc t⁻¹ * (φ z - φ b)
          ≤ t⁻¹ * (M + t * (K * ‖a - b‖)) :=
            mul_le_mul_of_nonneg_left hz_bound ht_inv_pos.le
        _ = t⁻¹ * M + (t⁻¹ * t) * (K * ‖a - b‖) := by ring
        _ = t⁻¹ * M + K * ‖a - b‖ := by rw [inv_mul_cancel₀ ht_pos.ne', one_mul]
    have h3 : t⁻¹ * M ≤ ε := by
      have ht_ge : (M + 1) / ε ≤ t := le_max_right _ _
      rw [inv_mul_eq_div, div_le_iff₀ ht_pos]
      have hM1 : M < M + 1 := lt_add_one M
      have hεM : M + 1 ≤ ε * t := (div_le_iff₀' hε).mp ht_ge
      linarith
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hle x y, ?_⟩
  rw [norm_sub_rev]
  exact hle y x

lemma continuous_add_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) => x + s • z) :=
  continuous_const.add (continuous_id.const_smul s)

lemma continuous_add_smul_add {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) => x + s • z + v) :=
  (continuous_add_smul x s).add continuous_const

lemma continuous_of_lip {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x y, |f x - f y| ≤ K * ‖x - y‖) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := (⟨K, hK⟩ : NNReal)) fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; exact hf x y).continuous

lemma integrable_exp_mul_norm_stdGaussian (d : ℕ) (A : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (A * ‖x‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [← map_pi_eq_stdGaussian, integrable_map_measure]
  · simp only [Function.comp_def]
    by_cases hA : A ≤ 0
    · refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hA (norm_nonneg _))
    · push Not at hA
      have h_int : Integrable (fun z : Fin d → ℝ =>
          ∏ i : Fin d, (Real.exp (A * z i) + Real.exp (-A * z i)))
          (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
        refine Integrable.fintype_prod (𝕜 := ℝ)
          (f := fun (_ : Fin d) (t : ℝ) => Real.exp (A * t) + Real.exp (-A * t))
          (μ := fun _ : Fin d => gaussianReal 0 1) fun i => ?_
        exact (integrable_exp_mul_gaussianReal A).add (integrable_exp_mul_gaussianReal (-A))
      refine h_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnorm : ‖WithLp.toLp 2 z‖ ≤ ∑ i : Fin d, |z i| := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        simpa only [Real.norm_eq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |z i|)
            (fun _ _ => abs_nonneg _)
      calc Real.exp (A * ‖WithLp.toLp 2 z‖)
          ≤ Real.exp (A * ∑ i : Fin d, |z i|) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm hA.le)
        _ = ∏ i : Fin d, Real.exp (A * |z i|) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ i : Fin d, (Real.exp (A * z i) + Real.exp (-A * z i)) := by
            refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
            rcases le_total 0 (z i) with hz | hz
            · rw [abs_of_nonneg hz]
              exact le_add_of_nonneg_right (Real.exp_pos _).le
            · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
              exact le_add_of_nonneg_left (Real.exp_pos _).le
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact Measurable.aemeasurable (by fun_prop)

lemma integrable_norm_pow_mul_exp_stdGaussian (d : ℕ) (p : ℕ) (A : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ p * Real.exp (A * ‖x‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (integrable_exp_mul_norm_stdGaussian d (|A| + 1)).const_mul (Nat.factorial p : ℝ) |>.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
  have hp : ‖x‖ ^ p ≤ (Nat.factorial p : ℝ) * Real.exp ‖x‖ := by
    have h1 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) p
    exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
  calc ‖x‖ ^ p * Real.exp (A * ‖x‖)
      ≤ ((Nat.factorial p : ℝ) * Real.exp ‖x‖) * Real.exp (|A| * ‖x‖) := by
        refine mul_le_mul hp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg x)
    _ = (Nat.factorial p : ℝ) * Real.exp ((|A| + 1) * ‖x‖) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

/-! ### Section 2: Coordinate Gaussian Formula, Cameron-Martin, and Convolution -/

lemma measure_pi_gaussianReal_eq_withDensity (d : ℕ) (m : Fin d → ℝ) {v : NNReal} (hv : v ≠ 0) :
    Measure.pi (fun i : Fin d => gaussianReal (m i) v) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal (m i) v (y i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h_eq : ∀ y : Fin d → ℝ,
      (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal (m i) v (y i))) y =
        ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal (m i) v) (y i)) := by
    intro y
    by_cases hy : y ∈ Set.univ.pi s
    · simp only [Set.indicator_of_mem hy, Set.mem_univ_pi] at hy ⊢
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i)]
    · simp only [Set.indicator_of_notMem hy]
      rw [Set.mem_univ_pi, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      have hprod : ∏ j : Fin d, (s j).indicator (gaussianPDFReal (m j) v) (y j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [Set.indicator_of_notMem hi]
      rw [hprod, ENNReal.ofReal_zero]
  have hint_pi : Integrable (fun y : Fin d → ℝ =>
      ∏ i : Fin d, (s i).indicator (gaussianPDFReal (m i) v) (y i))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (𝕜 := ℝ) (ι := Fin d) (E := ℝ)
      (f := fun (i : Fin d) (t : ℝ) => (s i).indicator (gaussianPDFReal (m i) v) t)
      (μ := fun _ : Fin d => (volume : Measure ℝ))
      fun i => (integrable_gaussianPDFReal (m i) v).indicator (hs i)
  have hint : Integrable (fun y : Fin d → ℝ =>
      ∏ i : Fin d, (s i).indicator (gaussianPDFReal (m i) v) (y i))
      (volume : Measure (Fin d → ℝ)) := by
    rwa [MeasureTheory.volume_pi]
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Fin d → ℝ))] fun y : Fin d → ℝ =>
      ∏ i : Fin d, (s i).indicator (gaussianPDFReal (m i) v) (y i) := by
    refine ae_of_all _ fun y => Finset.prod_nonneg fun i _ => ?_
    by_cases hy : y i ∈ s i
    · rw [Set.indicator_of_mem hy]; exact gaussianPDFReal_nonneg _ _ _
    · rw [Set.indicator_of_notMem hy]
  calc ∫⁻ y in Set.univ.pi s, ENNReal.ofReal (∏ i, gaussianPDFReal (m i) v (y i))
      = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal (m i) v) (y i)) := by
        rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
        exact lintegral_congr fun y => h_eq y
    _ = ENNReal.ofReal (∫ y : Fin d → ℝ,
          ∏ i, (s i).indicator (gaussianPDFReal (m i) v) (y i)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    _ = ENNReal.ofReal (∏ i : Fin d, ∫ y in s i, gaussianPDFReal (m i) v y) := by
        rw [integral_fintype_prod_volume_eq_prod]
        congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        rw [integral_indicator (hs i)]
    _ = ∏ i : Fin d, ENNReal.ofReal (∫ y in s i, gaussianPDFReal (m i) v y) := by
        rw [ENNReal.ofReal_prod_of_nonneg]
        intro i _
        exact setIntegral_nonneg (hs i) fun y _ => gaussianPDFReal_nonneg _ _ _
    _ = ∏ i : Fin d, gaussianReal (m i) v (s i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← gaussianReal_apply_eq_integral (m i) hv (s i)]

lemma measurableEquiv_map_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ENNReal) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have h1 : (e ⁻¹' s).indicator f = fun a => s.indicator (f ∘ e.symm) (e a) := by
    ext a
    by_cases ha : e a ∈ s <;> simp [Set.indicator, ha]
  rw [← lintegral_indicator (e.measurable hs), h1,
    ← lintegral_map ((hf.comp e.symm.measurable).indicator hs) e.measurable,
    lintegral_indicator hs]

lemma stdGaussian_map_add_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => x + s • z) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun z => ENNReal.ofReal
          ((Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ ^ d *
            Real.exp (- ‖z - x‖ ^ 2 / (2 * s ^ 2)))) := by
  set v : NNReal := Real.toNNReal (s ^ 2)
  have hv_coe : (v : ℝ) = s ^ 2 := Real.coe_toNNReal (s ^ 2) (sq_nonneg s)
  have hv_ne : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    linarith [sq_pos_of_pos hs]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun z => x + s • z) ∘ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2) ∘ (fun z : Fin d → ℝ => fun i => x i + s * z i) := by
    ext z i; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  erw [Measure.pi_map_pi (f := fun i t => x i + s * t)
    (fun i => Measurable.aemeasurable (by fun_prop))]
  have hmap_coord : (fun i : Fin d => (gaussianReal 0 1).map (fun t => x i + s * t)) =
      fun i : Fin d => gaussianReal (x i) v := by
    ext1 i
    have h1 : (fun t => x i + s * t) = (fun t => x i + t) ∘ (fun t => s * t) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · exact Subtype.ext (by simp [hv_coe])
  rw [hmap_coord, measure_pi_gaussianReal_eq_withDensity d x hv_ne]
  have hvp := PiLp.volume_preserving_toLp (Fin d)
  rw [← hvp.map_eq]
  have hmap_wd := measurableEquiv_map_withDensity (MeasurableEquiv.toLp 2 (Fin d → ℝ))
    (volume : Measure (Fin d → ℝ))
    (fun y => ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal (x i) v (y i)))
    (by fun_prop)
  erw [hmap_wd]
  congr 1
  ext z
  have hprod : ∏ i : Fin d, gaussianPDFReal (x i) v (z i) =
      (Real.sqrt (2 * Real.pi * s ^ 2))⁻¹ ^ d *
        Real.exp (- ‖z - x‖ ^ 2 / (2 * s ^ 2)) := by
    simp only [gaussianPDFReal, hv_coe]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
    congr 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  change ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal (x i) v (z i)) = _
  rw [hprod]

lemma stdGaussian_map_add {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => v + z) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
        (fun z => ENNReal.ofReal (Real.exp (⟪z, v⟫ - ‖v‖ ^ 2 / 2))) := by
  have h1 := stdGaussian_map_add_smul v one_pos
  have h0 := stdGaussian_map_add_smul (0 : EuclideanSpace ℝ (Fin d)) one_pos
  simp only [one_smul, one_pow, mul_one, sub_zero, zero_add] at h1 h0
  rw [Measure.map_id'] at h0
  rw [h1, h0, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1; ext z
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-‖z‖ ^ 2 / 2) := by positivity
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hnn]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real]
  ring

lemma stdGaussian_conv_smul {d : ℕ} (s t : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (fun p => s • p.1 + t • p.2) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => Real.sqrt (s ^ 2 + t ^ 2) • z) := by
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have h_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (⟪p.1, s • ξ⟫ * Complex.I) * Complex.exp (⟪p.2, t • ξ⟫ * Complex.I))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_split : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (⟪s • p.1 + t • p.2, ξ⟫ * Complex.I)) =
      fun p => Complex.exp (⟪p.1, s • ξ⟫ * Complex.I) * Complex.exp (⟪p.2, t • ξ⟫ * Complex.I) := by
    ext p
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← real_inner_smul_right, ← real_inner_smul_right,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  have hlhs : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Complex.exp (⟪s • p.1 + t • p.2, ξ⟫ * Complex.I)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (s • ξ) *
        charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (t • ξ) := by
    rw [h_split, integral_prod _ h_int]
    simp_rw [integral_const_mul, integral_mul_const, ← charFun_apply]
  have hrhs : ∫ z : EuclideanSpace ℝ (Fin d),
      Complex.exp (⟪Real.sqrt (s ^ 2 + t ^ 2) • z, ξ⟫ * Complex.I)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (Real.sqrt (s ^ 2 + t ^ 2) • ξ) := by
    rw [charFun_apply]
    congr 1; ext z
    rw [real_inner_smul_left, ← real_inner_smul_right]
  calc ∫ p, Complex.exp (⟪s • p.1 + t • p.2, ξ⟫ * Complex.I)
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
      = charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (s • ξ) *
          charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (t • ξ) := hlhs
    _ = Complex.exp (-‖s • ξ‖ ^ 2 / 2) * Complex.exp (-‖t • ξ‖ ^ 2 / 2) := by
        rw [charFun_stdGaussian, charFun_stdGaussian]
    _ = Complex.exp (-‖Real.sqrt (s ^ 2 + t ^ 2) • ξ‖ ^ 2 / 2) := by
        rw [← Complex.exp_add]
        congr 1
        have h_re : (-‖s • ξ‖ ^ 2 / 2 : ℝ) + (-‖t • ξ‖ ^ 2 / 2 : ℝ) =
            -‖Real.sqrt (s ^ 2 + t ^ 2) • ξ‖ ^ 2 / 2 := by
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))]
          ring
        have h_c := congrArg (fun r : ℝ => (r : ℂ)) h_re
        simpa [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div] using h_c
    _ = charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) (Real.sqrt (s ^ 2 + t ^ 2) • ξ) :=
        (charFun_stdGaussian _).symm
    _ = ∫ z, Complex.exp (⟪Real.sqrt (s ^ 2 + t ^ 2) • z, ξ⟫ * Complex.I)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := hrhs.symm

/-! ### Section 3: Gaussian Mollification and Uniform Derivative Bounds -/

noncomputable def gaussKer (d : ℕ) (δ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ^ d * Real.exp (- ‖u‖ ^ 2 / (2 * δ ^ 2))

lemma gaussKer_nonneg {d : ℕ} {δ : ℝ} (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussKer d δ u := by
  unfold gaussKer; positivity

lemma measurable_gaussKer {d : ℕ} {δ : ℝ} : Measurable (gaussKer d δ) := by
  unfold gaussKer; fun_prop

lemma integral_mul_gaussKer_eq_stdGaussian {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFm : Measurable F) :
    (∫ u : EuclideanSpace ℝ (Fin d), F u * gaussKer d δ u) =
      ∫ w : EuclideanSpace ℝ (Fin d), F (δ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hwd := stdGaussian_map_add_smul (0 : EuclideanSpace ℝ (Fin d)) hδ
  simp only [zero_add, sub_zero] at hwd
  change (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => δ • z) =
    (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun z => ENNReal.ofReal (gaussKer d δ z)) at hwd
  rw [← integral_map (by fun_prop) hFm.aestronglyMeasurable, hwd,
    integral_withDensity_eq_integral_toReal_smul measurable_gaussKer.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussKer_nonneg u), smul_eq_mul, mul_comm]

lemma integrable_mul_gaussKer_of_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFm : Measurable F)
    {C : ℝ} {m : ℕ} {A : ℝ}
    (hF : ∀ u, |F u| ≤ C * (1 + ‖u‖) ^ m * Real.exp (A * ‖u‖)) :
    Integrable (fun u => F u * gaussKer d δ u) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hC : 0 ≤ C := by
    have h0 := hF 0
    simp only [norm_zero, add_zero, one_pow, mul_one, mul_zero, Real.exp_zero] at h0
    exact le_trans (abs_nonneg _) h0
  have hwd := stdGaussian_map_add_smul (0 : EuclideanSpace ℝ (Fin d)) hδ
  simp only [zero_add, sub_zero] at hwd
  change (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => δ • z) =
    (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun z => ENNReal.ofReal (gaussKer d δ z)) at hwd
  have hint_std : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      C * (1 + δ * ‖w‖) ^ m * Real.exp ((A * δ) * ‖w‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h_upper : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
        C * 2 ^ m * (Real.exp ((A * δ) * ‖w‖) + δ ^ m * (‖w‖ ^ m * Real.exp ((A * δ) * ‖w‖))))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ((integrable_exp_mul_norm_stdGaussian d (A * δ)).add
        ((integrable_norm_pow_mul_exp_stdGaussian d m (A * δ)).const_mul (δ ^ m))).const_mul _
    refine h_upper.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + δ * ‖w‖) ^ m ≤ 2 ^ m * (1 + (δ * ‖w‖) ^ m) := by
      have hle : 1 + δ * ‖w‖ ≤ 2 * max 1 (δ * ‖w‖) := by
        have : 1 ≤ max 1 (δ * ‖w‖) := le_max_left _ _
        have : δ * ‖w‖ ≤ max 1 (δ * ‖w‖) := le_max_right _ _
        linarith
      calc (1 + δ * ‖w‖) ^ m
          ≤ (2 * max 1 (δ * ‖w‖)) ^ m := pow_le_pow_left₀ (by positivity) hle m
        _ = 2 ^ m * (max 1 (δ * ‖w‖)) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (1 + (δ * ‖w‖) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 (δ * ‖w‖) with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
            · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
    calc C * (1 + δ * ‖w‖) ^ m * Real.exp ((A * δ) * ‖w‖)
        ≤ C * (2 ^ m * (1 + (δ * ‖w‖) ^ m)) * Real.exp ((A * δ) * ‖w‖) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (Real.exp_pos _).le
      _ = C * 2 ^ m * (Real.exp ((A * δ) * ‖w‖) + δ ^ m * (‖w‖ ^ m * Real.exp ((A * δ) * ‖w‖))) := by
          rw [mul_pow]; ring
  have hint_F_std : Integrable (fun w : EuclideanSpace ℝ (Fin d) => F (δ • w))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine hint_std.mono' (hFm.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    convert hF (δ • w) using 2
    · rw [norm_smul, Real.norm_of_nonneg hδ.le]
    · rw [norm_smul, Real.norm_of_nonneg hδ.le]; ring
  have hint_wd : Integrable F
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun z => ENNReal.ofReal (gaussKer d δ z))) := by
    rw [← hwd]
    exact (integrable_map_measure hFm.aestronglyMeasurable (by fun_prop)).mpr hint_F_std
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussKer.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint_wd
  refine hint_wd.congr (ae_of_all _ fun u => ?_)
  simp [ENNReal.toReal_ofReal (gaussKer_nonneg u), smul_eq_mul, mul_comm]

noncomputable def phiMoll {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, φ (x + δ • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

noncomputable def gaussConv {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (P : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), φ z * P (z - x) * gaussKer d δ (z - x)

lemma phiMoll_eq_gaussConv {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    phiMoll φ δ x = gaussConv φ δ (fun _ => 1) x := by
  unfold phiMoll gaussConv gaussKer
  have hwd := stdGaussian_map_add_smul x hδ
  rw [← integral_map (by fun_prop) hφm.aestronglyMeasurable, hwd,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one, mul_comm]

lemma integrable_gaussConv {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖))
    {δ : ℝ} (hδ : 0 < δ) {P : EuclideanSpace ℝ (Fin d) → ℝ} (hPm : Measurable P)
    {C : ℝ} {m : ℕ} (hP : ∀ u, |P u| ≤ C * (1 + ‖u‖) ^ m)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z => φ z * P (z - x) * gaussKer d δ (z - x)) volume := by
  have hK : 0 ≤ K := by
    have h0 := hlin 0; simp at h0; exact le_trans (abs_nonneg _) h0
  have hC : 0 ≤ C := by
    have h0 := hP 0; simp at h0; exact le_trans (abs_nonneg _) h0
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
  rw [← hmp.integrable_comp_emb (Homeomorph.addLeft x).measurableEmbedding]
  simp only [Function.comp_def, add_sub_cancel_left]
  refine integrable_mul_gaussKer_of_bound hδ (by fun_prop) (C := K * (1 + ‖x‖) * C)
    (m := m + 1) (A := 0) fun u => ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  have h1 : |φ (x + u)| ≤ K * (1 + ‖x‖) * (1 + ‖u‖) := by
    calc |φ (x + u)| ≤ K * (1 + ‖x + u‖) := hlin (x + u)
      _ ≤ K * (1 + (‖x‖ + ‖u‖)) := by gcongr; exact norm_add_le x u
      _ ≤ K * ((1 + ‖x‖) * (1 + ‖u‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          nlinarith [norm_nonneg x, norm_nonneg u]
      _ = K * (1 + ‖x‖) * (1 + ‖u‖) := by ring
  calc |φ (x + u) * P u| = |φ (x + u)| * |P u| := abs_mul _ _
    _ ≤ (K * (1 + ‖x‖) * (1 + ‖u‖)) * (C * (1 + ‖u‖) ^ m) :=
        mul_le_mul h1 (hP u) (abs_nonneg _) (by positivity)
    _ = K * (1 + ‖x‖) * C * (1 + ‖u‖) ^ (m + 1) := by rw [pow_succ]; ring

lemma hasDerivAt_gaussConv {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖))
    {δ : ℝ} (hδ : 0 < δ) (h : EuclideanSpace ℝ (Fin d))
    {P DP : EuclideanSpace ℝ (Fin d) → ℝ} (hPm : Measurable P) (hDPm : Measurable DP)
    (hP_deriv : ∀ u, HasDerivAt (fun s : ℝ => P (u - s • h)) (DP u) 0)
    {C : ℝ} {m : ℕ} (hP_bound : ∀ u, |P u| ≤ C * (1 + ‖u‖) ^ m ∧ |DP u| ≤ C * (1 + ‖u‖) ^ m)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => gaussConv φ δ P (x + s • h))
      (gaussConv φ δ (fun u => DP u + (⟪u, h⟫ / δ ^ 2) * P u) (x + r • h)) r := by
  have hK : 0 ≤ K := by have h0 := hlin 0; simp at h0; exact le_trans (abs_nonneg _) h0
  have hC : 0 ≤ C := by have h0 := (hP_bound 0).1; simp at h0; exact le_trans (abs_nonneg _) h0
  suffices h0 : ∀ x0 : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun s : ℝ => gaussConv φ δ P (x0 + s • h))
        (gaussConv φ δ (fun u => DP u + (⟪u, h⟫ / δ ^ 2) * P u) x0) 0 by
    have hs := (h0 (x + r • h)).comp_of_eq r ((hasDerivAt_id r).sub_const r) (sub_self r).symm
    rw [mul_one] at hs
    refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    congr 1; simp only [id_eq, sub_smul]; abel
  intro x0
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s z => φ z * P (z - (x0 + s • h)) * gaussKer d δ (z - (x0 + s • h))
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s z => φ z * (DP (z - (x0 + s • h)) +
      (⟪z - (x0 + s • h), h⟫ / δ ^ 2) * P (z - (x0 + s • h))) *
      gaussKer d δ (z - (x0 + s • h))
  let C_b : ℝ := K * (1 + ‖x0‖) * C * (1 + ‖h‖) ^ (m + 1) * (1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    C_b * (1 + ‖z - x0‖) ^ (m + 2) * Real.exp ((‖h‖ / δ ^ 2) * ‖z - x0‖) * gaussKer d δ (z - x0)
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall fun s =>
      (Measurable.mul (Measurable.mul hφm (hPm.comp (by fun_prop)))
        (measurable_gaussKer.comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    simp only [F, zero_smul, add_zero]
    exact integrable_gaussConv hφm hlin hδ hPm (fun u => (hP_bound u).1) x0
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (Measurable.mul (Measurable.mul hφm (Measurable.add (hDPm.comp (by fun_prop))
      (Measurable.mul (by fun_prop) (hPm.comp (by fun_prop)))))
      (measurable_gaussKer.comp (by fun_prop))).aestronglyMeasurable
  have h_bound_int : Integrable bound volume := by
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x0
    rw [← hmp.integrable_comp_emb (Homeomorph.addLeft x0).measurableEmbedding]
    simp only [Function.comp_def, bound, add_sub_cancel_left]
    exact integrable_mul_gaussKer_of_bound hδ (by fun_prop) (C := C_b) (m := m + 2)
      (A := ‖h‖ / δ ^ 2) fun u => le_of_eq (abs_of_nonneg (by positivity))
  have h_bound : ∀ z : EuclideanSpace ℝ (Fin d), ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖F' s z‖ ≤ bound z := by
    intro z s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    set u := z - x0
    set v := z - (x0 + s • h)
    have hv_eq : v = u - s • h := by simp only [v, u]; abel
    have h1u : 1 + ‖v‖ ≤ (1 + ‖h‖) * (1 + ‖u‖) := by
      have hn : ‖v‖ ≤ ‖u‖ + ‖h‖ := by
        calc ‖v‖ = ‖u - s • h‖ := by rw [hv_eq]
          _ ≤ ‖u‖ + ‖s • h‖ := norm_sub_le _ _
          _ = ‖u‖ + |s| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖u‖ + 1 * ‖h‖ := by gcongr
          _ = ‖u‖ + ‖h‖ := by rw [one_mul]
      nlinarith [norm_nonneg u, norm_nonneg h]
    have h_ker : gaussKer d δ v ≤ Real.exp ((‖h‖ / δ ^ 2) * ‖u‖) * gaussKer d δ u := by
      unfold gaussKer
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * ⟪u, h⟫ + s ^ 2 * ‖h‖ ^ 2 := by
        rw [hv_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      have hcs : s * ⟪u, h⟫ ≤ ‖h‖ * ‖u‖ := by
        calc s * ⟪u, h⟫ ≤ |s * ⟪u, h⟫| := le_abs_self _
          _ = |s| * |⟪u, h⟫| := abs_mul _ _
          _ ≤ 1 * (‖u‖ * ‖h‖) := mul_le_mul hs.le (abs_real_inner_le_norm u h)
              (abs_nonneg _) zero_le_one
          _ = ‖h‖ * ‖u‖ := by ring
      have h2δ : 0 < 2 * δ ^ 2 := by positivity
      rw [← sub_nonneg]
      have hid : ‖h‖ / δ ^ 2 * ‖u‖ + -‖u‖ ^ 2 / (2 * δ ^ 2) - -‖v‖ ^ 2 / (2 * δ ^ 2) =
          (2 * (‖h‖ * ‖u‖ - s * ⟪u, h⟫) + s ^ 2 * ‖h‖ ^ 2) / (2 * δ ^ 2) := by
        rw [hsq]; field_simp; ring
      rw [hid]
      exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) h2δ.le
    have hφu : |φ z| ≤ K * (1 + ‖x0‖) * (1 + ‖u‖) := by
      have hz_eq : z = x0 + u := by simp only [u]; abel
      calc |φ z| ≤ K * (1 + ‖x0 + u‖) := by rw [hz_eq]; exact hlin (x0 + u)
        _ ≤ K * (1 + (‖x0‖ + ‖u‖)) := by gcongr; exact norm_add_le x0 u
        _ ≤ K * ((1 + ‖x0‖) * (1 + ‖u‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ hK
            nlinarith [norm_nonneg x0, norm_nonneg u]
        _ = K * (1 + ‖x0‖) * (1 + ‖u‖) := by ring
    have hP_part : |DP v + (⟪v, h⟫ / δ ^ 2) * P v| ≤
        C * (1 + ‖h‖) ^ (m + 1) * (1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2) * (1 + ‖u‖) ^ (m + 1) := by
      have hDP_b := (hP_bound v).2
      have hP_b := (hP_bound v).1
      have hinner : |⟪v, h⟫ / δ ^ 2| ≤ (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hδ)]
        have hvh : |⟪v, h⟫| ≤ ‖v‖ * ‖h‖ := abs_real_inner_le_norm v h
        have hv_norm : ‖v‖ ≤ ‖u‖ + ‖h‖ := by
          calc ‖v‖ = ‖u - s • h‖ := by rw [hv_eq]
            _ ≤ ‖u‖ + ‖s • h‖ := norm_sub_le _ _
            _ = ‖u‖ + |s| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖u‖ + 1 * ‖h‖ := by gcongr
            _ = ‖u‖ + ‖h‖ := by rw [one_mul]
        calc |⟪v, h⟫| / δ ^ 2 ≤ (‖v‖ * ‖h‖) / δ ^ 2 := by gcongr
          _ ≤ ((‖u‖ + ‖h‖) * ‖h‖) / δ ^ 2 := by gcongr
          _ = (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖) := by ring
      have h1 : |DP v + (⟪v, h⟫ / δ ^ 2) * P v| ≤
          (1 + (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖)) * (C * (1 + ‖v‖) ^ m) := by
        calc |DP v + (⟪v, h⟫ / δ ^ 2) * P v|
            ≤ |DP v| + |(⟪v, h⟫ / δ ^ 2) * P v| := abs_add_le _ _
          _ = |DP v| + |⟪v, h⟫ / δ ^ 2| * |P v| := by rw [abs_mul]
          _ ≤ C * (1 + ‖v‖) ^ m + (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖) * (C * (1 + ‖v‖) ^ m) := by
              gcongr
          _ = (1 + (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖)) * (C * (1 + ‖v‖) ^ m) := by ring
      have h2 : 1 + (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖) ≤
          (1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2) * (1 + ‖u‖) := by
        have hsqh : (‖h‖ / δ ^ 2) * ‖h‖ = ‖h‖ ^ 2 / δ ^ 2 := by ring
        have hnn1 : 0 ≤ ‖h‖ / δ ^ 2 := by positivity
        have hnn2 : 0 ≤ ‖u‖ := norm_nonneg u
        calc 1 + (‖h‖ / δ ^ 2) * (‖u‖ + ‖h‖)
            = 1 + (‖h‖ / δ ^ 2) * ‖u‖ + ‖h‖ ^ 2 / δ ^ 2 := by rw [mul_add, hsqh]; ring
          _ ≤ (1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2) * (1 + ‖u‖) := by
              have hnn3 : 0 ≤ ‖h‖ ^ 2 / δ ^ 2 := by positivity
              nlinarith
      have h3 : (1 + ‖v‖) ^ m ≤ (1 + ‖h‖) ^ (m + 1) * (1 + ‖u‖) ^ m := by
        calc (1 + ‖v‖) ^ m ≤ ((1 + ‖h‖) * (1 + ‖u‖)) ^ m :=
              pow_le_pow_left₀ (by positivity) h1u m
          _ = (1 + ‖h‖) ^ m * (1 + ‖u‖) ^ m := mul_pow _ _ _
          _ ≤ (1 + ‖h‖) ^ (m + 1) * (1 + ‖u‖) ^ m :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg h)) (Nat.le_succ m))
                (by positivity)
      calc |DP v + (⟪v, h⟫ / δ ^ 2) * P v|
          ≤ ((1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2) * (1 + ‖u‖)) *
              (C * ((1 + ‖h‖) ^ (m + 1) * (1 + ‖u‖) ^ m)) :=
            le_trans h1 (mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hC) (by positivity) (by positivity))
        _ = C * (1 + ‖h‖) ^ (m + 1) * (1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2) * (1 + ‖u‖) ^ (m + 1) := by
            rw [pow_succ]; ring
    rw [Real.norm_eq_abs]
    calc |F' s z|
        = |φ z| * |DP v + (⟪v, h⟫ / δ ^ 2) * P v| * |gaussKer d δ v| := by
          simp only [F', v, abs_mul]
      _ = |φ z| * |DP v + (⟪v, h⟫ / δ ^ 2) * P v| * gaussKer d δ v := by
          rw [abs_of_nonneg (gaussKer_nonneg v)]
      _ ≤ (K * (1 + ‖x0‖) * (1 + ‖u‖)) *
            (C * (1 + ‖h‖) ^ (m + 1) * (1 + ‖h‖ ^ 2 / δ ^ 2 + ‖h‖ / δ ^ 2) * (1 + ‖u‖) ^ (m + 1)) *
            (Real.exp ((‖h‖ / δ ^ 2) * ‖u‖) * gaussKer d δ u) := by
          refine mul_le_mul (mul_le_mul hφu hP_part (abs_nonneg _) (by positivity))
            h_ker (gaussKer_nonneg v) (by positivity)
      _ = bound z := by
          simp only [bound, u]
          rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]
          ring
  have h_diff : ∀ z : EuclideanSpace ℝ (Fin d), ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun r => F r z) (F' s z) s := by
    intro z s _
    set u := z - x0
    set v := z - (x0 + s • h)
    have hv_eq : v = u - s • h := by simp only [v, u]; abel
    have hP_at_s : HasDerivAt (fun r : ℝ => P (z - (x0 + r • h))) (DP v) s := by
      have h1 := (hP_deriv v).comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
      rw [mul_one] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      dsimp only [Function.comp_def, v]
      congr 1; simp only [id_eq, sub_smul]; abel
    have hker_at_s : HasDerivAt (fun r : ℝ => gaussKer d δ (z - (x0 + r • h)))
        ((⟪v, h⟫ / δ ^ 2) * gaussKer d δ v) s := by
      have h_norm_sq : HasDerivAt (fun r : ℝ => ‖z - (x0 + r • h)‖ ^ 2) (-2 * ⟪v, h⟫) s := by
        have h_eq : (fun r : ℝ => ‖z - (x0 + r • h)‖ ^ 2) =
            fun r => ‖u‖ ^ 2 - 2 * r * ⟪u, h⟫ + r ^ 2 * ‖h‖ ^ 2 := by
          ext r
          have hsub : z - (x0 + r • h) = u - r • h := by simp only [u]; abel
          rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
          ring
        rw [h_eq]
        have hd1 : HasDerivAt (fun r : ℝ => ‖u‖ ^ 2 - 2 * r * ⟪u, h⟫ + r ^ 2 * ‖h‖ ^ 2)
            (0 - 2 * 1 * ⟪u, h⟫ + (2 * s ^ 1) * ‖h‖ ^ 2) s :=
          ((hasDerivAt_const s (‖u‖ ^ 2)).sub
            (((hasDerivAt_id s).const_mul 2).mul_const ⟪u, h⟫)).add
            ((hasDerivAt_pow 2 s).mul_const (‖h‖ ^ 2))
        convert hd1 using 1
        rw [hv_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      have h_exp : HasDerivAt
          (fun r : ℝ => (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ^ d *
            Real.exp (-(‖z - (x0 + r • h)‖ ^ 2) / (2 * δ ^ 2)))
          ((Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ^ d *
            (Real.exp (-(‖z - (x0 + s • h)‖ ^ 2) / (2 * δ ^ 2)) * (-(-2 * ⟪v, h⟫) / (2 * δ ^ 2)))) s :=
        ((h_norm_sq.neg.div_const (2 * δ ^ 2)).exp).const_mul
          ((Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ^ d)
      refine h_exp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => rfl) |>.congr_deriv ?_
      dsimp only [gaussKer, v]
      have hδ2 : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
      field_simp [hδ2]
    have h_prod := (hP_at_s.mul hker_at_s).const_mul (φ z)
    refine h_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp [F]; ring)
      |>.congr_deriv ?_
    dsimp only [F', v]; ring
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    hF_meas hF_int hF'_meas (ae_of_all _ h_bound) h_bound_int (ae_of_all _ h_diff)).2
  refine (h_main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  dsimp only [F', gaussConv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zero_smul, add_zero]

lemma integral_gaussConv_one_deriv_eq_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : EuclideanSpace ℝ (Fin d)) {P DP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hPm : Measurable P) (hDPm : Measurable DP)
    (hP_deriv : ∀ u, HasDerivAt (fun s : ℝ => P (u - s • h)) (DP u) 0)
    {C : ℝ} {m : ℕ} (hP_bound : ∀ u, |P u| ≤ C * (1 + ‖u‖) ^ m ∧ |DP u| ≤ C * (1 + ‖u‖) ^ m) :
    ∫ u : EuclideanSpace ℝ (Fin d),
      (DP u + (⟪u, h⟫ / δ ^ 2) * P u) * gaussKer d δ u = 0 := by
  have hconst : ∀ s : ℝ,
      gaussConv (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) δ P (0 + s • h) =
        ∫ u : EuclideanSpace ℝ (Fin d), P u * gaussKer d δ u := by
    intro s
    unfold gaussConv
    simp_rw [one_mul]
    exact integral_sub_right_eq_self (μ := volume) (fun u => P u * gaussKer d δ u) (0 + s • h)
  have hd := hasDerivAt_gaussConv (φ := fun _ => (1 : ℝ)) (by fun_prop) (K := 1)
    (fun z => by norm_num) hδ h hPm hDPm hP_deriv hP_bound 0 0
  have hd' : HasDerivAt (fun _ : ℝ => ∫ u : EuclideanSpace ℝ (Fin d), P u * gaussKer d δ u)
      (gaussConv (fun _ => (1 : ℝ)) δ (fun u => DP u + (⟪u, h⟫ / δ ^ 2) * P u) (0 + (0 : ℝ) • h)) 0 :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hconst s).symm)
  have hd0 := hasDerivAt_const (0 : ℝ) (∫ u : EuclideanSpace ℝ (Fin d), P u * gaussKer d δ u)
  have heq := hd'.unique hd0
  simp only [zero_smul, add_zero] at heq
  unfold gaussConv at heq
  simpa only [one_mul, sub_zero] using heq

lemma abs_gaussConv_le_of_lip_zero_mean {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφm : Measurable φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖))
    {δ : ℝ} (hδ : 0 < δ) {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQm : Measurable Q)
    {C : ℝ} {m : ℕ} (hQ : ∀ u, |Q u| ≤ C * (1 + ‖u‖) ^ m)
    (hQ0 : ∫ u : EuclideanSpace ℝ (Fin d), Q u * gaussKer d δ u = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    |gaussConv φ δ Q x| ≤ ∫ u : EuclideanSpace ℝ (Fin d), K * ‖u‖ * |Q u| * gaussKer d δ u := by
  have hint1 : Integrable (fun z => φ z * Q (z - x) * gaussKer d δ (z - x)) volume :=
    integrable_gaussConv hφm hlin hδ hQm hQ x
  have hint2 : Integrable (fun z => φ x * Q (z - x) * gaussKer d δ (z - x)) volume := by
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
    rw [← hmp.integrable_comp_emb (Homeomorph.addLeft x).measurableEmbedding]
    simp only [Function.comp_def, add_sub_cancel_left, mul_assoc]
    exact (integrable_mul_gaussKer_of_bound hδ hQm (C := C) (m := m) (A := 0)
      (fun u => by simpa using hQ u)).const_mul (φ x)
  have hsub : gaussConv φ δ Q x =
      ∫ z, (φ z - φ x) * Q (z - x) * gaussKer d δ (z - x) := by
    have h0 : ∫ z, φ x * Q (z - x) * gaussKer d δ (z - x) = 0 := by
      have hmp := integral_sub_right_eq_self (μ := volume) (fun u => φ x * Q u * gaussKer d δ u) x
      rw [hmp]
      simp_rw [mul_assoc]
      rw [integral_const_mul, hQ0, mul_zero]
    unfold gaussConv
    rw [← sub_zero (∫ z, _), ← h0, ← integral_sub hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    ring
  have hch : gaussConv φ δ Q x =
      ∫ u : EuclideanSpace ℝ (Fin d), (φ (x + u) - φ x) * Q u * gaussKer d δ u := by
    rw [hsub, ← integral_add_left_eq_self (μ := volume)
      (fun z => (φ z - φ x) * Q (z - x) * gaussKer d δ (z - x)) x]
    simp only [add_sub_cancel_left]
  rw [hch]
  have hint_rhs : Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
      K * ‖u‖ * |Q u| * gaussKer d δ u) volume := by
    refine integrable_mul_gaussKer_of_bound hδ (by fun_prop) (C := K * C) (m := m + 1) (A := 0)
      fun u => ?_
    rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (by positivity)]
    calc K * ‖u‖ * |Q u| ≤ K * (1 + ‖u‖) * (C * (1 + ‖u‖) ^ m) := by
          gcongr
          · linarith
          · exact hQ u
      _ = K * C * (1 + ‖u‖) ^ (m + 1) := by rw [pow_succ]; ring
  calc |∫ u : EuclideanSpace ℝ (Fin d), (φ (x + u) - φ x) * Q u * gaussKer d δ u|
      ≤ ∫ u : EuclideanSpace ℝ (Fin d), |(φ (x + u) - φ x) * Q u * gaussKer d δ u| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun u : EuclideanSpace ℝ (Fin d) => (φ (x + u) - φ x) * Q u * gaussKer d δ u)
    _ ≤ ∫ u : EuclideanSpace ℝ (Fin d), K * ‖u‖ * |Q u| * gaussKer d δ u := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u => abs_nonneg _) hint_rhs
          (ae_of_all _ fun u => ?_)
        simp only [abs_mul, abs_of_nonneg (gaussKer_nonneg u)]
        have hlipu : |φ (x + u) - φ x| ≤ K * ‖u‖ := by
          simpa using hlip (x + u) x
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hlipu le_rfl (abs_nonneg _) (by positivity)) (gaussKer_nonneg u)

lemma phiMoll_convexOn {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖))
    (hφc : Continuous φ) (δ : ℝ) :
    ConvexOn ℝ Set.univ (phiMoll φ δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hint : ∀ w : EuclideanSpace ℝ (Fin d),
      Integrable (fun z => φ (w + δ • z)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro w
    have hK : 0 ≤ K := by have h0 := hlin 0; simp at h0; exact le_trans (abs_nonneg _) h0
    refine ((integrable_exp_mul_norm_stdGaussian d |δ|).const_mul
      (K * (1 + ‖w‖))).mono' (hφc.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hn : ‖w + δ • z‖ ≤ ‖w‖ + |δ| * ‖z‖ := by
      calc ‖w + δ • z‖ ≤ ‖w‖ + ‖δ • z‖ := norm_add_le _ _
        _ = ‖w‖ + |δ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h1 : 1 + |δ| * ‖z‖ ≤ Real.exp (|δ| * ‖z‖) := by
      linarith [Real.add_one_le_exp (|δ| * ‖z‖)]
    have hn_nn : 0 ≤ |δ| * ‖z‖ := mul_nonneg (abs_nonneg δ) (norm_nonneg z)
    calc |φ (w + δ • z)| ≤ K * (1 + ‖w + δ • z‖) := hlin _
      _ ≤ K * (1 + ‖w‖ + |δ| * ‖z‖) := by rw [add_assoc 1 ‖w‖]; gcongr
      _ ≤ K * ((1 + ‖w‖) * (1 + |δ| * ‖z‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          nlinarith [norm_nonneg w, hn_nn]
      _ ≤ K * ((1 + ‖w‖) * Real.exp (|δ| * ‖z‖)) := by gcongr
      _ = K * (1 + ‖w‖) * Real.exp (|δ| * ‖z‖) := by ring
  unfold phiMoll
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
  refine integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b)) fun z => ?_
  have heq : (a • x + b • y) + δ • z = a • (x + δ • z) + b • (y + δ • z) := by
    rw [smul_add, smul_add]
    calc (a • x + b • y) + δ • z = a • x + b • y + (a + b) • (δ • z) := by rw [hab, one_smul]
      _ = a • x + b • y + (a • (δ • z) + b • (δ • z)) := by rw [add_smul]
      _ = (a • x + a • (δ • z)) + (b • y + b • (δ • z)) := by abel
  rw [heq]
  simpa only [smul_eq_mul] using hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma phiMoll_lipschitz {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {K K_lin : ℝ} (_hK : 0 ≤ K) (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K_lin * (1 + ‖z‖)) (hφc : Continuous φ) (δ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |phiMoll φ δ x - phiMoll φ δ y| ≤ K * ‖x - y‖ := by
  have hK_lin : 0 ≤ K_lin := by simpa using (abs_nonneg (φ 0)).trans (hlin 0)
  have hint : ∀ w : EuclideanSpace ℝ (Fin d),
      Integrable (fun z => φ (w + δ • z)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro w
    refine ((integrable_exp_mul_norm_stdGaussian d |δ|).const_mul
      (K_lin * (1 + ‖w‖))).mono' (hφc.comp (continuous_add_smul w δ)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hn : ‖w + δ • z‖ ≤ ‖w‖ + |δ| * ‖z‖ := by
      calc ‖w + δ • z‖ ≤ ‖w‖ + ‖δ • z‖ := norm_add_le _ _
        _ = ‖w‖ + |δ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h1 : 1 + |δ| * ‖z‖ ≤ Real.exp (|δ| * ‖z‖) := by
      linarith [Real.add_one_le_exp (|δ| * ‖z‖)]
    have hn_nn : 0 ≤ |δ| * ‖z‖ := mul_nonneg (abs_nonneg δ) (norm_nonneg z)
    calc |φ (w + δ • z)| ≤ K_lin * (1 + ‖w + δ • z‖) := hlin _
      _ ≤ K_lin * (1 + ‖w‖ + |δ| * ‖z‖) := by rw [add_assoc 1 ‖w‖]; gcongr
      _ ≤ K_lin * ((1 + ‖w‖) * (1 + |δ| * ‖z‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK_lin
          nlinarith [norm_nonneg w, hn_nn]
      _ ≤ K_lin * (1 + ‖w‖) * Real.exp (|δ| * ‖z‖) := by
          rw [mul_assoc]; gcongr
  unfold phiMoll
  rw [← integral_sub (hint x) (hint y)]
  calc |∫ z, (φ (x + δ • z) - φ (y + δ • z)) ∂(stdGaussian _)|
      ≤ ∫ z, |φ (x + δ • z) - φ (y + δ • z)| ∂(stdGaussian _) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun z => φ (x + δ • z) - φ (y + δ • z))
    _ ≤ ∫ z, (K * ‖x - y‖) ∂(stdGaussian _) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun z => ?_)
        simpa [add_sub_add_right_eq_sub] using hlip (x + δ • z) (y + δ • z)
    _ = K * ‖x - y‖ := by simp

lemma phiMoll_sub_le {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) (hφc : Continuous φ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |phiMoll φ δ x - φ x| ≤ |δ| * K * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _) := by
  have hint : Integrable (fun z => φ (x + δ • z)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine ((integrable_exp_mul_norm_stdGaussian d |δ|).const_mul
      (K * (1 + ‖x‖))).mono' (hφc.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hn : ‖x + δ • z‖ ≤ ‖x‖ + |δ| * ‖z‖ := by
      calc ‖x + δ • z‖ ≤ ‖x‖ + ‖δ • z‖ := norm_add_le _ _
        _ = ‖x‖ + |δ| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h1 : 1 + |δ| * ‖z‖ ≤ Real.exp (|δ| * ‖z‖) := by
      linarith [Real.add_one_le_exp (|δ| * ‖z‖)]
    have hn_nn : 0 ≤ |δ| * ‖z‖ := mul_nonneg (abs_nonneg δ) (norm_nonneg z)
    calc |φ (x + δ • z)| ≤ K * (1 + ‖x + δ • z‖) := hlin _
      _ ≤ K * (1 + ‖x‖ + |δ| * ‖z‖) := by rw [add_assoc 1 ‖x‖]; gcongr
      _ ≤ K * ((1 + ‖x‖) * (1 + |δ| * ‖z‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          nlinarith [norm_nonneg x, hn_nn]
      _ ≤ K * (1 + ‖x‖) * Real.exp (|δ| * ‖z‖) := by rw [mul_assoc]; gcongr
  have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
  unfold phiMoll
  have hcx : φ x = ∫ z : EuclideanSpace ℝ (Fin d), φ x ∂(stdGaussian _) := by simp
  rw [hcx, ← integral_sub hint (integrable_const _)]
  calc |∫ z, (φ (x + δ • z) - φ x) ∂(stdGaussian _)|
      ≤ ∫ z, |φ (x + δ • z) - φ x| ∂(stdGaussian _) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z => φ (x + δ • z) - φ x)
    _ ≤ ∫ z, (|δ| * K * ‖z‖) ∂(stdGaussian _) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hint_n.const_mul _) (ae_of_all _ fun z => ?_)
        have h1 := hlip (x + δ • z) x
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
        linarith
    _ = |δ| * K * ∫ z, ‖z‖ ∂(stdGaussian _) := integral_const_mul _ _

/-! #### Explicit polynomial kernels P1..P4 and D1..D4 of phiMoll -/

noncomputable def kerP1 {d : ℕ} (δ : ℝ) (h1 u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪u, h1⟫ / δ ^ 2

noncomputable def kerP2 {d : ℕ} (δ : ℝ) (h1 h2 u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(⟪h1, h2⟫ / δ ^ 2) + (⟪u, h1⟫ * ⟪u, h2⟫) / δ ^ 4

noncomputable def kerP3 {d : ℕ} (δ : ℝ) (h1 h2 h3 u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫ + ⟪u, h3⟫ * ⟪h1, h2⟫) / δ ^ 4 +
    (⟪u, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫) / δ ^ 6

noncomputable def kerDP3 {d : ℕ} (δ : ℝ) (h1 h2 h3 h4 u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫) / δ ^ 4 -
    (⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
      ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫) / δ ^ 6

noncomputable def kerP4 {d : ℕ} (δ : ℝ) (h1 h2 h3 h4 u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  kerDP3 δ h1 h2 h3 h4 u + (⟪u, h4⟫ / δ ^ 2) * kerP3 δ h1 h2 h3 u

lemma hasDerivAt_inner_sub_smul {d : ℕ} (u h v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => ⟪u - s • h, v⟫) (-⟪h, v⟫) 0 := by
  have heq : (fun s : ℝ => ⟪u - s • h, v⟫) = fun s => ⟪u, v⟫ - s * ⟪h, v⟫ := by
    ext s; rw [inner_sub_left, real_inner_smul_left]
  rw [heq]
  have hd := (hasDerivAt_const (0 : ℝ) ⟪u, v⟫).sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪h, v⟫)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  ring

lemma kerP1_hasDerivAt {d : ℕ} (δ : ℝ) (h1 h2 u : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => kerP1 δ h1 (u - s • h2)) (-(⟪h1, h2⟫ / δ ^ 2)) 0 := by
  unfold kerP1
  refine ((hasDerivAt_inner_sub_smul u h2 h1).div_const (δ ^ 2)).congr_deriv ?_
  rw [real_inner_comm h2 h1, neg_div]

lemma kerP2_hasDerivAt {d : ℕ} (δ : ℝ) (h1 h2 h3 u : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => kerP2 δ h1 h2 (u - s • h3))
      (-(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫) / δ ^ 4) 0 := by
  unfold kerP2
  have hd := ((hasDerivAt_inner_sub_smul u h3 h1).mul (hasDerivAt_inner_sub_smul u h3 h2)).div_const (δ ^ 4)
  have hd2 := (hasDerivAt_const (0 : ℝ) (-(⟪h1, h2⟫ / δ ^ 2))).add hd
  refine (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  simp only [zero_smul, sub_zero]; ring

lemma kerP3_hasDerivAt {d : ℕ} (δ : ℝ) (h1 h2 h3 h4 u : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => kerP3 δ h1 h2 h3 (u - s • h4)) (kerDP3 δ h1 h2 h3 h4 u) 0 := by
  unfold kerP3 kerDP3
  have d1 := hasDerivAt_inner_sub_smul u h4 h1
  have d2 := hasDerivAt_inner_sub_smul u h4 h2
  have d3 := hasDerivAt_inner_sub_smul u h4 h3
  have hlin1 : HasDerivAt (fun s : ℝ =>
      -(⟪h3, h1⟫ * ⟪u - s • h4, h2⟫ + ⟪u - s • h4, h1⟫ * ⟪h3, h2⟫ + ⟪u - s • h4, h3⟫ * ⟪h1, h2⟫) / δ ^ 4)
      ((⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫) / δ ^ 4) 0 := by
    have ha := ((d2.const_mul ⟪h3, h1⟫).add (d1.mul_const ⟪h3, h2⟫)).add (d3.mul_const ⟪h1, h2⟫)
    refine ((ha.neg.div_const (δ ^ 4)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  have hcub : HasDerivAt (fun s : ℝ => (⟪u - s • h4, h1⟫ * ⟪u - s • h4, h2⟫ * ⟪u - s • h4, h3⟫) / δ ^ 6)
      (-(⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
        ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫) / δ ^ 6) 0 := by
    have h12 := d1.mul d2
    have h123 := h12.mul d3
    refine ((h123.div_const (δ ^ 6)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, sub_zero]; ring
  refine ((hlin1.add hcub).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  ring

lemma kerP1_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (h1 u : EuclideanSpace ℝ (Fin d)) :
    |kerP1 δ h1 u| ≤ (1 / δ ^ 2) * ‖h1‖ * (1 + ‖u‖) ^ 1 := by
  unfold kerP1
  rw [abs_div, abs_of_pos (sq_pos_of_pos hδ), pow_one]
  have hcs := abs_real_inner_le_norm u h1
  have hu : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
  calc |⟪u, h1⟫| / δ ^ 2 ≤ (‖u‖ * ‖h1‖) / δ ^ 2 := by gcongr
    _ ≤ ((1 + ‖u‖) * ‖h1‖) / δ ^ 2 := by gcongr
    _ = (1 / δ ^ 2) * ‖h1‖ * (1 + ‖u‖) := by ring

lemma kerP2_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (h1 h2 u : EuclideanSpace ℝ (Fin d)) :
    |kerP2 δ h1 h2 u| ≤ (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖) * (1 + ‖u‖) ^ 2 := by
  unfold kerP2
  have h12 : |⟪h1, h2⟫| ≤ ‖h1‖ * ‖h2‖ := abs_real_inner_le_norm h1 h2
  have hu1 : |⟪u, h1⟫| ≤ ‖u‖ * ‖h1‖ := abs_real_inner_le_norm u h1
  have hu2 : |⟪u, h2⟫| ≤ ‖u‖ * ‖h2‖ := abs_real_inner_le_norm u h2
  have h_one : (1 : ℝ) ≤ (1 + ‖u‖) ^ 2 := by
    have : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
    nlinarith
  have h_u2 : ‖u‖ ^ 2 ≤ (1 + ‖u‖) ^ 2 := by
    gcongr; linarith
  calc |-(⟪h1, h2⟫ / δ ^ 2) + (⟪u, h1⟫ * ⟪u, h2⟫) / δ ^ 4|
      ≤ |-(⟪h1, h2⟫ / δ ^ 2)| + |(⟪u, h1⟫ * ⟪u, h2⟫) / δ ^ 4| := abs_add_le _ _
    _ = |⟪h1, h2⟫| / δ ^ 2 + |⟪u, h1⟫| * |⟪u, h2⟫| / δ ^ 4 := by
        rw [abs_neg, abs_div, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hδ),
          abs_of_pos (pow_pos hδ 4)]
    _ ≤ (‖h1‖ * ‖h2‖) / δ ^ 2 + (‖u‖ * ‖h1‖) * (‖u‖ * ‖h2‖) / δ ^ 4 := by gcongr
    _ = (‖h1‖ * ‖h2‖) * (1 / δ ^ 2 + ‖u‖ ^ 2 / δ ^ 4) := by ring
    _ ≤ (‖h1‖ * ‖h2‖) * ((1 + ‖u‖) ^ 2 / δ ^ 2 + (1 + ‖u‖) ^ 2 / δ ^ 4) := by
        gcongr
    _ = (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖) * (1 + ‖u‖) ^ 2 := by ring

lemma kerP3_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (h1 h2 h3 u : EuclideanSpace ℝ (Fin d)) :
    |kerP3 δ h1 h2 h3 u| ≤ (3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3 := by
  unfold kerP3
  have h31 := abs_real_inner_le_norm h3 h1
  have h32 := abs_real_inner_le_norm h3 h2
  have h12 := abs_real_inner_le_norm h1 h2
  have hu1 := abs_real_inner_le_norm u h1
  have hu2 := abs_real_inner_le_norm u h2
  have hu3 := abs_real_inner_le_norm u h3
  have h_u1 : ‖u‖ ≤ (1 + ‖u‖) ^ 3 :=
    calc ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
      _ ≤ (1 + ‖u‖) ^ 3 := le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg u)) (by norm_num)
  have h_u3 : ‖u‖ ^ 3 ≤ (1 + ‖u‖) ^ 3 := by gcongr; linarith
  have hp1 : |⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫ + ⟪u, h3⟫ * ⟪h1, h2⟫| ≤
      3 * (‖h1‖ * ‖h2‖ * ‖h3‖) * ‖u‖ := by
    calc |⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫ + ⟪u, h3⟫ * ⟪h1, h2⟫|
        ≤ |⟪h3, h1⟫| * |⟪u, h2⟫| + |⟪u, h1⟫| * |⟪h3, h2⟫| + |⟪u, h3⟫| * |⟪h1, h2⟫| := by
          have := abs_add_le (⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫) (⟪u, h3⟫ * ⟪h1, h2⟫)
          have := abs_add_le (⟪h3, h1⟫ * ⟪u, h2⟫) (⟪u, h1⟫ * ⟪h3, h2⟫)
          simp only [abs_mul] at *
          linarith
      _ ≤ (‖h3‖ * ‖h1‖) * (‖u‖ * ‖h2‖) + (‖u‖ * ‖h1‖) * (‖h3‖ * ‖h2‖) +
            (‖u‖ * ‖h3‖) * (‖h1‖ * ‖h2‖) := by gcongr
      _ = 3 * (‖h1‖ * ‖h2‖ * ‖h3‖) * ‖u‖ := by ring
  calc |-(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫ + ⟪u, h3⟫ * ⟪h1, h2⟫) / δ ^ 4 +
        (⟪u, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫) / δ ^ 6|
      ≤ |-(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫ + ⟪u, h3⟫ * ⟪h1, h2⟫)| / δ ^ 4 +
          |⟪u, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫| / δ ^ 6 := by
        have := abs_add_le (-(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫ + ⟪u, h3⟫ * ⟪h1, h2⟫) / δ ^ 4)
          ((⟪u, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫) / δ ^ 6)
        rwa [abs_div, abs_div, abs_of_pos (pow_pos hδ 4), abs_of_pos (pow_pos hδ 6)] at this
    _ ≤ (3 * (‖h1‖ * ‖h2‖ * ‖h3‖) * ‖u‖) / δ ^ 4 +
          ((‖u‖ * ‖h1‖) * (‖u‖ * ‖h2‖) * (‖u‖ * ‖h3‖)) / δ ^ 6 := by
        rw [abs_neg, abs_mul, abs_mul]
        gcongr
    _ = (‖h1‖ * ‖h2‖ * ‖h3‖) * (3 * ‖u‖ / δ ^ 4 + ‖u‖ ^ 3 / δ ^ 6) := by ring
    _ ≤ (‖h1‖ * ‖h2‖ * ‖h3‖) * (3 * (1 + ‖u‖) ^ 3 / δ ^ 4 + (1 + ‖u‖) ^ 3 / δ ^ 6) := by
        gcongr
    _ = (3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3 := by ring

lemma kerDP3_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (h1 h2 h3 h4 u : EuclideanSpace ℝ (Fin d)) :
    |kerDP3 δ h1 h2 h3 h4 u| ≤
      (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 3 := by
  unfold kerDP3
  have h31 := abs_real_inner_le_norm h3 h1
  have h42 := abs_real_inner_le_norm h4 h2
  have h41 := abs_real_inner_le_norm h4 h1
  have h32 := abs_real_inner_le_norm h3 h2
  have h43 := abs_real_inner_le_norm h4 h3
  have h12 := abs_real_inner_le_norm h1 h2
  have hu1 := abs_real_inner_le_norm u h1
  have hu2 := abs_real_inner_le_norm u h2
  have hu3 := abs_real_inner_le_norm u h3
  have h_one : (1 : ℝ) ≤ (1 + ‖u‖) ^ 3 :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg u))
  have h_u2 : ‖u‖ ^ 2 ≤ (1 + ‖u‖) ^ 3 := by
    have : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
    have : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
    nlinarith [sq_nonneg ‖u‖]
  have ha : |⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫| ≤
      3 * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) := by
    have t1 := abs_add_le (⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫) (⟪h4, h3⟫ * ⟪h1, h2⟫)
    have t2 := abs_add_le (⟪h3, h1⟫ * ⟪h4, h2⟫) (⟪h4, h1⟫ * ⟪h3, h2⟫)
    simp only [abs_mul] at *
    calc |⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫|
        ≤ |⟪h3, h1⟫| * |⟪h4, h2⟫| + |⟪h4, h1⟫| * |⟪h3, h2⟫| + |⟪h4, h3⟫| * |⟪h1, h2⟫| := by
          linarith
      _ ≤ (‖h3‖ * ‖h1‖) * (‖h4‖ * ‖h2‖) + (‖h4‖ * ‖h1‖) * (‖h3‖ * ‖h2‖) +
            (‖h4‖ * ‖h3‖) * (‖h1‖ * ‖h2‖) := by gcongr
      _ = 3 * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) := by ring
  have hb : |⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
      ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫| ≤ 3 * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * ‖u‖ ^ 2 := by
    have t1 := abs_add_le (⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫)
      (⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫)
    have t2 := abs_add_le (⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫) (⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫)
    simp only [abs_mul] at *
    calc |⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
          ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫|
        ≤ |⟪h4, h1⟫| * |⟪u, h2⟫| * |⟪u, h3⟫| + |⟪u, h1⟫| * |⟪h4, h2⟫| * |⟪u, h3⟫| +
            |⟪u, h1⟫| * |⟪u, h2⟫| * |⟪h4, h3⟫| := by linarith
      _ ≤ (‖h4‖ * ‖h1‖) * (‖u‖ * ‖h2‖) * (‖u‖ * ‖h3‖) +
            (‖u‖ * ‖h1‖) * (‖h4‖ * ‖h2‖) * (‖u‖ * ‖h3‖) +
            (‖u‖ * ‖h1‖) * (‖u‖ * ‖h2‖) * (‖h4‖ * ‖h3‖) := by gcongr
      _ = 3 * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * ‖u‖ ^ 2 := by ring
  calc |((⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫) / δ ^ 4) -
        ((⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
          ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫) / δ ^ 6)|
      ≤ |⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫| / δ ^ 4 +
          |⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
            ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫| / δ ^ 6 := by
        have := abs_sub ((⟪h3, h1⟫ * ⟪h4, h2⟫ + ⟪h4, h1⟫ * ⟪h3, h2⟫ + ⟪h4, h3⟫ * ⟪h1, h2⟫) / δ ^ 4)
          ((⟪h4, h1⟫ * ⟪u, h2⟫ * ⟪u, h3⟫ + ⟪u, h1⟫ * ⟪h4, h2⟫ * ⟪u, h3⟫ +
            ⟪u, h1⟫ * ⟪u, h2⟫ * ⟪h4, h3⟫) / δ ^ 6)
        rwa [abs_div, abs_div, abs_of_pos (pow_pos hδ 4), abs_of_pos (pow_pos hδ 6)] at this
    _ ≤ (3 * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖)) / δ ^ 4 +
          (3 * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * ‖u‖ ^ 2) / δ ^ 6 := by gcongr
    _ = (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (3 * 1 / δ ^ 4 + 3 * ‖u‖ ^ 2 / δ ^ 6) := by ring
    _ ≤ (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (3 * (1 + ‖u‖) ^ 3 / δ ^ 4 + 3 * (1 + ‖u‖) ^ 3 / δ ^ 6) := by
        gcongr
    _ = (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 3 := by ring

lemma kerP4_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (h1 h2 h3 h4 u : EuclideanSpace ℝ (Fin d)) :
    |kerP4 δ h1 h2 h3 h4 u| ≤
      (3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 4 := by
  unfold kerP4
  have hd3 := kerDP3_bound hδ h1 h2 h3 h4 u
  have hp3 := kerP3_bound hδ h1 h2 h3 u
  have hu4 : |⟪u, h4⟫ / δ ^ 2| ≤ (1 / δ ^ 2) * ‖h4‖ * (1 + ‖u‖) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hδ)]
    have hcs := abs_real_inner_le_norm u h4
    have : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
    calc |⟪u, h4⟫| / δ ^ 2 ≤ (‖u‖ * ‖h4‖) / δ ^ 2 := by gcongr
      _ ≤ ((1 + ‖u‖) * ‖h4‖) / δ ^ 2 := by gcongr
      _ = (1 / δ ^ 2) * ‖h4‖ * (1 + ‖u‖) := by ring
  have h1u : (1 + ‖u‖) ^ 3 ≤ (1 + ‖u‖) ^ 4 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by norm_num)
  calc |kerDP3 δ h1 h2 h3 h4 u + (⟪u, h4⟫ / δ ^ 2) * kerP3 δ h1 h2 h3 u|
      ≤ |kerDP3 δ h1 h2 h3 h4 u| + |⟪u, h4⟫ / δ ^ 2| * |kerP3 δ h1 h2 h3 u| := by
        simpa only [abs_mul] using (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 3 +
          ((1 / δ ^ 2) * ‖h4‖ * (1 + ‖u‖)) *
            ((3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3) := by gcongr
    _ ≤ (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 4 +
          (3 / δ ^ 6 + 1 / δ ^ 8) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 4 := by
        have h_eq : ((1 / δ ^ 2) * ‖h4‖ * (1 + ‖u‖)) *
              ((3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3) =
            (3 / δ ^ 6 + 1 / δ ^ 8) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 4 := by
          rw [show (1 + ‖u‖) ^ 4 = (1 + ‖u‖) * (1 + ‖u‖) ^ 3 by ring]; ring
        rw [h_eq]
        gcongr
    _ = (3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) * (1 + ‖u‖) ^ 4 := by
        ring

lemma gaussConv_lipschitz {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hPm : Measurable P)
    {C : ℝ} {m : ℕ} (hP : ∀ u, |P u| ≤ C * (1 + ‖u‖) ^ m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |gaussConv φ δ P x - gaussConv φ δ P y| ≤ L * ‖x - y‖ := by
  have hC : 0 ≤ C := by have h0 := hP 0; simp at h0; exact le_trans (abs_nonneg _) h0
  have hint_P : Integrable (fun u : EuclideanSpace ℝ (Fin d) => |P u| * gaussKer d δ u) volume :=
    integrable_mul_gaussKer_of_bound hδ hPm.abs (C := C) (m := m) (A := 0)
      (fun u => by simpa [abs_abs] using hP u)
  refine ⟨K * ∫ u : EuclideanSpace ℝ (Fin d), |P u| * gaussKer d δ u,
    mul_nonneg hK (integral_nonneg fun u => mul_nonneg (abs_nonneg _) (gaussKer_nonneg u)),
    fun x y => ?_⟩
  have hshift : ∀ w : EuclideanSpace ℝ (Fin d),
      gaussConv φ δ P w = ∫ u : EuclideanSpace ℝ (Fin d), φ (w + u) * P u * gaussKer d δ u := by
    intro w
    unfold gaussConv
    rw [← integral_add_left_eq_self (fun z => φ z * P (z - w) * gaussKer d δ (z - w)) w]
    simp only [add_sub_cancel_left]
  have hint_w : ∀ w : EuclideanSpace ℝ (Fin d),
      Integrable (fun u : EuclideanSpace ℝ (Fin d) => φ (w + u) * P u * gaussKer d δ u) volume := by
    intro w
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) w
    have heq_f : (fun u : EuclideanSpace ℝ (Fin d) => φ (w + u) * P u * gaussKer d δ u) =
        (fun z => φ z * P (z - w) * gaussKer d δ (z - w)) ∘ (fun u => w + u) := by
      ext u; simp
    have h_emb : MeasurableEmbedding (fun u : EuclideanSpace ℝ (Fin d) => w + u) :=
      (Homeomorph.addLeft w).measurableEmbedding
    rw [heq_f, hmp.integrable_comp_emb h_emb]
    exact integrable_gaussConv hφm hlin hδ hPm hP w
  rw [hshift x, hshift y, ← integral_sub (hint_w x) (hint_w y)]
  calc |∫ u, (φ (x + u) * P u * gaussKer d δ u - φ (y + u) * P u * gaussKer d δ u)|
      ≤ ∫ u, |φ (x + u) * P u * gaussKer d δ u - φ (y + u) * P u * gaussKer d δ u| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun u => φ (x + u) * P u * gaussKer d δ u - φ (y + u) * P u * gaussKer d δ u)
    _ ≤ ∫ u, (K * ‖x - y‖) * (|P u| * gaussKer d δ u) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hint_P.const_mul _) (ae_of_all _ fun u => ?_)
        have heq : φ (x + u) * P u * gaussKer d δ u - φ (y + u) * P u * gaussKer d δ u =
            (φ (x + u) - φ (y + u)) * (P u * gaussKer d δ u) := by ring
        simp only [heq, abs_mul, abs_of_nonneg (gaussKer_nonneg u)]
        have hl := hlip (x + u) (y + u)
        simp only [add_sub_add_right_eq_sub] at hl
        exact mul_le_mul_of_nonneg_right hl (mul_nonneg (abs_nonneg (P u)) (gaussKer_nonneg u))
    _ = (K * ‖x - y‖) * ∫ u, |P u| * gaussKer d δ u := integral_const_mul _ _
    _ = (K * ∫ u, |P u| * gaussKer d δ u) * ‖x - y‖ := by ring

lemma gaussConv_bounds_package {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M1 M2 M3 M4 : ℝ), 0 ≤ M1 ∧ 0 ≤ M2 ∧ 0 ≤ M3 ∧ 0 ≤ M4 ∧
      (∀ x h1, |gaussConv φ δ (kerP1 δ h1) x| ≤ M1 * ‖h1‖) ∧
      (∀ x h1 h2, |gaussConv φ δ (kerP2 δ h1 h2) x| ≤ M2 * ‖h1‖ * ‖h2‖) ∧
      (∀ x h1 h2 h3, |gaussConv φ δ (kerP3 δ h1 h2 h3) x| ≤ M3 * ‖h1‖ * ‖h2‖ * ‖h3‖) ∧
      (∀ x h1 h2 h3 h4, |gaussConv φ δ (kerP4 δ h1 h2 h3 h4) x| ≤ M4 * ‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) := by
  have hφm : Measurable φ := hφc.measurable
  set I1 := ∫ u : EuclideanSpace ℝ (Fin d), K * ‖u‖ * ((1 / δ ^ 2) * (1 + ‖u‖)) * gaussKer d δ u
  set I2 := ∫ u : EuclideanSpace ℝ (Fin d), K * ‖u‖ * ((1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 2) * gaussKer d δ u
  set I3 := ∫ u : EuclideanSpace ℝ (Fin d), K * ‖u‖ * ((3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 3) * gaussKer d δ u
  set I4 := ∫ u : EuclideanSpace ℝ (Fin d), K * ‖u‖ * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 4) * gaussKer d δ u
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun u => mul_nonneg (by positivity) (gaussKer_nonneg u)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun u => mul_nonneg (by positivity) (gaussKer_nonneg u)
  have hI3_nn : 0 ≤ I3 := integral_nonneg fun u => mul_nonneg (by positivity) (gaussKer_nonneg u)
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun u => mul_nonneg (by positivity) (gaussKer_nonneg u)
  refine ⟨I1, I2, I3, I4, hI1_nn, hI2_nn, hI3_nn, hI4_nn, ?_, ?_, ?_, ?_⟩
  · intro x h1
    have h0 : ∫ u : EuclideanSpace ℝ (Fin d), kerP1 δ h1 u * gaussKer d δ u = 0 := by
      have hz := integral_gaussConv_one_deriv_eq_zero hδ h1 (P := fun _ => (1 : ℝ)) (DP := fun _ => 0)
        (by fun_prop) (by fun_prop) (fun u => hasDerivAt_const 0 (1 : ℝ))
        (C := 1) (m := 0) (fun u => by norm_num)
      simpa [kerP1] using hz
    have hbd := abs_gaussConv_le_of_lip_zero_mean hφm hK hlip hlin hδ
      (Q := kerP1 δ h1) (by unfold kerP1; fun_prop) (C := (1 / δ ^ 2) * ‖h1‖) (m := 1)
      (fun u => by simpa only [pow_one] using kerP1_bound hδ h1 u) h0 x
    have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
        (K * ‖u‖ * ((1 / δ ^ 2) * (1 + ‖u‖)) * gaussKer d δ u)) volume :=
      integrable_mul_gaussKer_of_bound hδ (by fun_prop) (C := K * (1 / δ ^ 2)) (m := 2) (A := 0)
        fun u => by
          rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (by positivity), sq (1 + ‖u‖)]
          have : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
          have hpos : 0 ≤ 1 / δ ^ 2 := by positivity
          calc K * ‖u‖ * ((1 / δ ^ 2) * (1 + ‖u‖))
              ≤ K * (1 + ‖u‖) * ((1 / δ ^ 2) * (1 + ‖u‖)) := by gcongr
            _ = K * (1 / δ ^ 2) * ((1 + ‖u‖) * (1 + ‖u‖)) := by ring
    refine hbd.trans ?_
    calc ∫ u, K * ‖u‖ * |kerP1 δ h1 u| * gaussKer d δ u
        ≤ ∫ u, ‖h1‖ * (K * ‖u‖ * ((1 / δ ^ 2) * (1 + ‖u‖)) * gaussKer d δ u) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (by positivity) (gaussKer_nonneg u))
            (hint1.const_mul _) (ae_of_all _ fun u => ?_)
          have hp := kerP1_bound hδ h1 u
          rw [pow_one] at hp
          calc K * ‖u‖ * |kerP1 δ h1 u| * gaussKer d δ u
              ≤ K * ‖u‖ * ((1 / δ ^ 2) * ‖h1‖ * (1 + ‖u‖)) * gaussKer d δ u := by
                gcongr; exact gaussKer_nonneg u
            _ = ‖h1‖ * (K * ‖u‖ * ((1 / δ ^ 2) * (1 + ‖u‖)) * gaussKer d δ u) := by ring
      _ = I1 * ‖h1‖ := by rw [integral_const_mul]; ring
  · intro x h1 h2
    have h0 : ∫ u : EuclideanSpace ℝ (Fin d), kerP2 δ h1 h2 u * gaussKer d δ u = 0 := by
      have hz := integral_gaussConv_one_deriv_eq_zero hδ h2 (P := kerP1 δ h1)
        (DP := fun _ => -(⟪h1, h2⟫ / δ ^ 2)) (by unfold kerP1; fun_prop) (by fun_prop)
        (kerP1_hasDerivAt δ h1 h2)
        (C := (1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖)) (m := 1) fun u => by
          have h12n : 1 ≤ 1 + ‖h2‖ := le_add_of_nonneg_right (norm_nonneg h2)
          have h12s : ‖h2‖ ≤ 1 + ‖h2‖ := le_add_of_nonneg_left zero_le_one
          have h1u : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
          refine ⟨?_, ?_⟩
          · refine (kerP1_bound hδ h1 u).trans ?_
            rw [pow_one]
            calc (1 / δ ^ 2) * ‖h1‖ * (1 + ‖u‖)
                = (1 / δ ^ 2) * ‖h1‖ * 1 * (1 + ‖u‖) := by ring
              _ ≤ (1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖) * (1 + ‖u‖) := by gcongr
          · rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
            have hcs := abs_real_inner_le_norm h1 h2
            calc |⟪h1, h2⟫| / δ ^ 2 ≤ (‖h1‖ * ‖h2‖) / δ ^ 2 := by gcongr
              _ = (1 / δ ^ 2) * ‖h1‖ * ‖h2‖ * 1 := by ring
              _ ≤ (1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖) * (1 + ‖u‖) ^ 1 := by
                  rw [pow_one]; gcongr
      refine hz.symm.trans ?_ |>.symm
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      unfold kerP1 kerP2; ring
    have hbd := abs_gaussConv_le_of_lip_zero_mean hφm hK hlip hlin hδ
      (Q := kerP2 δ h1 h2) (by unfold kerP2; fun_prop)
      (C := (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖)) (m := 2)
      (fun u => kerP2_bound hδ h1 h2 u) h0 x
    have hint2 : Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
        K * ‖u‖ * ((1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 2) * gaussKer d δ u) volume :=
      integrable_mul_gaussKer_of_bound hδ (by fun_prop) (C := K * (1 / δ ^ 2 + 1 / δ ^ 4))
        (m := 3) (A := 0) fun u => by
          rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (by positivity)]
          have : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
          have : 0 ≤ 1 / δ ^ 2 + 1 / δ ^ 4 := by positivity
          calc K * ‖u‖ * ((1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 2)
              ≤ K * (1 + ‖u‖) * ((1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 2) := by gcongr
            _ = K * (1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 3 := by ring
    refine hbd.trans ?_
    calc ∫ u, K * ‖u‖ * |kerP2 δ h1 h2 u| * gaussKer d δ u
        ≤ ∫ u, (‖h1‖ * ‖h2‖) * (K * ‖u‖ * ((1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 2) * gaussKer d δ u) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (by positivity) (gaussKer_nonneg u))
            (hint2.const_mul _) (ae_of_all _ fun u => ?_)
          have hp := kerP2_bound hδ h1 h2 u
          calc K * ‖u‖ * |kerP2 δ h1 h2 u| * gaussKer d δ u
              ≤ K * ‖u‖ * ((1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖) * (1 + ‖u‖) ^ 2) * gaussKer d δ u := by
                gcongr; exact gaussKer_nonneg u
            _ = (‖h1‖ * ‖h2‖) * (K * ‖u‖ * ((1 / δ ^ 2 + 1 / δ ^ 4) * (1 + ‖u‖) ^ 2) * gaussKer d δ u) := by
                ring
      _ = I2 * ‖h1‖ * ‖h2‖ := by rw [integral_const_mul]; ring
  · intro x h1 h2 h3
    have h0 : ∫ u : EuclideanSpace ℝ (Fin d), kerP3 δ h1 h2 h3 u * gaussKer d δ u = 0 := by
      let C2 := (1 / δ ^ 2 + 1 / δ ^ 4 + 2 / δ ^ 4) * (‖h1‖ * ‖h2‖ * (1 + ‖h3‖))
      have hbd2 : ∀ u : EuclideanSpace ℝ (Fin d),
          |kerP2 δ h1 h2 u| ≤ C2 * (1 + ‖u‖) ^ 2 ∧
          |-(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫) / δ ^ 4| ≤ C2 * (1 + ‖u‖) ^ 2 := by
        intro u
        have h1u : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
        have h3n : 1 ≤ 1 + ‖h3‖ := le_add_of_nonneg_right (norm_nonneg h3)
        have h3s : ‖h3‖ ≤ 1 + ‖h3‖ := le_add_of_nonneg_left zero_le_one
        have hu1 : ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
        refine ⟨?_, ?_⟩
        · refine (kerP2_bound hδ h1 h2 u).trans ?_
          have hc : 1 / δ ^ 2 + 1 / δ ^ 4 ≤ 1 / δ ^ 2 + 1 / δ ^ 4 + 2 / δ ^ 4 :=
            le_add_of_nonneg_right (by positivity)
          calc (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖) * (1 + ‖u‖) ^ 2
              = (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖ * 1) * (1 + ‖u‖) ^ 2 := by ring
            _ ≤ C2 * (1 + ‖u‖) ^ 2 := by dsimp only [C2]; gcongr
        · rw [abs_div, abs_of_pos (pow_pos hδ 4), abs_neg]
          have t1 := abs_add_le (⟪h3, h1⟫ * ⟪u, h2⟫) (⟪u, h1⟫ * ⟪h3, h2⟫)
          have h31 := abs_real_inner_le_norm h3 h1
          have hu2 := abs_real_inner_le_norm u h2
          have hu1' := abs_real_inner_le_norm u h1
          have h32 := abs_real_inner_le_norm h3 h2
          rw [abs_mul, abs_mul] at t1
          have hc : 2 / δ ^ 4 ≤ 1 / δ ^ 2 + 1 / δ ^ 4 + 2 / δ ^ 4 :=
            le_add_of_nonneg_left (by positivity)
          calc |⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫| / δ ^ 4
              ≤ (|⟪h3, h1⟫| * |⟪u, h2⟫| + |⟪u, h1⟫| * |⟪h3, h2⟫|) / δ ^ 4 := by gcongr
            _ ≤ (‖h3‖ * ‖h1‖ * (‖u‖ * ‖h2‖) + ‖u‖ * ‖h1‖ * (‖h3‖ * ‖h2‖)) / δ ^ 4 := by gcongr
            _ = (2 / δ ^ 4) * (‖h1‖ * ‖h2‖ * ‖h3‖) * ‖u‖ := by ring
            _ ≤ C2 * (1 + ‖u‖) ^ 2 := by dsimp only [C2]; gcongr
      have hz := integral_gaussConv_one_deriv_eq_zero hδ h3 (P := kerP2 δ h1 h2)
        (DP := fun u => -(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫) / δ ^ 4)
        (by unfold kerP2; fun_prop) (by fun_prop) (kerP2_hasDerivAt δ h1 h2 h3) hbd2
      refine hz.symm.trans ?_ |>.symm
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      unfold kerP2 kerP3; ring
    have hbd := abs_gaussConv_le_of_lip_zero_mean hφm hK hlip hlin hδ
      (Q := kerP3 δ h1 h2 h3) (by unfold kerP3; fun_prop)
      (C := (3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖)) (m := 3)
      (fun u => kerP3_bound hδ h1 h2 h3 u) h0 x
    have hint3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
        K * ‖u‖ * ((3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 3) * gaussKer d δ u) volume :=
      integrable_mul_gaussKer_of_bound hδ (by fun_prop) (C := K * (3 / δ ^ 4 + 1 / δ ^ 6))
        (m := 4) (A := 0) fun u => by
          rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (by positivity)]
          have : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
          have : 0 ≤ 3 / δ ^ 4 + 1 / δ ^ 6 := by positivity
          calc K * ‖u‖ * ((3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 3)
              ≤ K * (1 + ‖u‖) * ((3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 3) := by gcongr
            _ = K * (3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 4 := by ring
    refine hbd.trans ?_
    calc ∫ u, K * ‖u‖ * |kerP3 δ h1 h2 h3 u| * gaussKer d δ u
        ≤ ∫ u, (‖h1‖ * ‖h2‖ * ‖h3‖) *
            (K * ‖u‖ * ((3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 3) * gaussKer d δ u) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (by positivity) (gaussKer_nonneg u))
            (hint3.const_mul _) (ae_of_all _ fun u => ?_)
          have hp := kerP3_bound hδ h1 h2 h3 u
          calc K * ‖u‖ * |kerP3 δ h1 h2 h3 u| * gaussKer d δ u
              ≤ K * ‖u‖ * ((3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3) *
                  gaussKer d δ u := by gcongr; exact gaussKer_nonneg u
            _ = (‖h1‖ * ‖h2‖ * ‖h3‖) *
                  (K * ‖u‖ * ((3 / δ ^ 4 + 1 / δ ^ 6) * (1 + ‖u‖) ^ 3) * gaussKer d δ u) := by ring
      _ = I3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by rw [integral_const_mul]; ring
  · intro x h1 h2 h3 h4
    have h0 : ∫ u : EuclideanSpace ℝ (Fin d), kerP4 δ h1 h2 h3 h4 u * gaussKer d δ u = 0 := by
      let C3 := (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * (1 + ‖h4‖))
      have hbd3 : ∀ u : EuclideanSpace ℝ (Fin d),
          |kerP3 δ h1 h2 h3 u| ≤ C3 * (1 + ‖u‖) ^ 3 ∧
          |kerDP3 δ h1 h2 h3 h4 u| ≤ C3 * (1 + ‖u‖) ^ 3 := by
        intro u
        have h4s : ‖h4‖ ≤ 1 + ‖h4‖ := le_add_of_nonneg_left zero_le_one
        have h4n : 1 ≤ 1 + ‖h4‖ := le_add_of_nonneg_right (norm_nonneg h4)
        have hc : 3 / δ ^ 4 + 1 / δ ^ 6 ≤ 3 / δ ^ 4 + 3 / δ ^ 6 := by gcongr; norm_num
        refine ⟨?_, ?_⟩
        · refine (kerP3_bound hδ h1 h2 h3 u).trans ?_
          dsimp only [C3]
          calc (3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3
              = (3 / δ ^ 4 + 1 / δ ^ 6) * ((‖h1‖ * ‖h2‖ * ‖h3‖) * 1) * (1 + ‖u‖) ^ 3 := by ring
            _ ≤ (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * (1 + ‖h4‖)) * (1 + ‖u‖) ^ 3 := by
                have : 0 ≤ ‖h1‖ * ‖h2‖ * ‖h3‖ := by positivity
                gcongr
        · refine (kerDP3_bound hδ h1 h2 h3 h4 u).trans ?_
          dsimp only [C3]
          gcongr
      exact integral_gaussConv_one_deriv_eq_zero hδ h4 (P := kerP3 δ h1 h2 h3)
        (DP := kerDP3 δ h1 h2 h3 h4) (by unfold kerP3; fun_prop) (by unfold kerDP3; fun_prop)
        (kerP3_hasDerivAt δ h1 h2 h3 h4) hbd3
    have hbd := abs_gaussConv_le_of_lip_zero_mean hφm hK hlip hlin hδ
      (Q := kerP4 δ h1 h2 h3 h4) (by unfold kerP4 kerDP3 kerP3; fun_prop)
      (C := (3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖)) (m := 4)
      (fun u => kerP4_bound hδ h1 h2 h3 h4 u) h0 x
    have hint4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
        K * ‖u‖ * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 4) * gaussKer d δ u) volume :=
      integrable_mul_gaussKer_of_bound hδ (by fun_prop)
        (C := K * (3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8)) (m := 5) (A := 0) fun u => by
          rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (by positivity)]
          have : ‖u‖ ≤ 1 + ‖u‖ := le_add_of_nonneg_left zero_le_one
          have : 0 ≤ 3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8 := by positivity
          calc K * ‖u‖ * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 4)
              ≤ K * (1 + ‖u‖) * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 4) := by gcongr
            _ = K * (3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 5 := by ring
    refine hbd.trans ?_
    calc ∫ u, K * ‖u‖ * |kerP4 δ h1 h2 h3 h4 u| * gaussKer d δ u
        ≤ ∫ u, (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) *
            (K * ‖u‖ * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 4) * gaussKer d δ u) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (by positivity) (gaussKer_nonneg u))
            (hint4.const_mul _) (ae_of_all _ fun u => ?_)
          have hp := kerP4_bound hδ h1 h2 h3 h4 u
          calc K * ‖u‖ * |kerP4 δ h1 h2 h3 h4 u| * gaussKer d δ u
              ≤ K * ‖u‖ * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) *
                  (1 + ‖u‖) ^ 4) * gaussKer d δ u := by gcongr; exact gaussKer_nonneg u
            _ = (‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖) *
                  (K * ‖u‖ * ((3 / δ ^ 4 + 6 / δ ^ 6 + 1 / δ ^ 8) * (1 + ‖u‖) ^ 4) * gaussKer d δ u) := by
                ring
      _ = I4 * ‖h1‖ * ‖h2‖ * ‖h3‖ * ‖h4‖ := by rw [integral_const_mul]; ring

/-! ### Section 4: Gaussian IBP, Value Function, PDE, Discrete Boue-Dupuis, and Final Proof -/

lemma integral_mul_deriv_gaussianReal {f f' : ℝ → ℝ}
    (hf_deriv : ∀ t, HasDerivAt f (f' t) t)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf_bound : ∀ t, |f t| ≤ C * Real.exp (A * |t|) ∧ |f' t| ≤ C * Real.exp (A * |t|)) :
    ∫ t : ℝ, t * f t ∂(gaussianReal 0 1) = ∫ t : ℝ, f' t ∂(gaussianReal 0 1) := by
  have hint_fn : ∀ (p : ℕ), Integrable (fun t : ℝ => |t| ^ p * Real.exp (A * |t|))
      (gaussianReal 0 1) := by
    intro p
    have h_exp : ∀ B : ℝ, Integrable (fun t : ℝ => Real.exp (B * |t|)) (gaussianReal 0 1) := by
      intro B
      refine ((integrable_exp_mul_gaussianReal B).add
        (integrable_exp_mul_gaussianReal (-B))).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos ht, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    refine ((h_exp (A + 1)).const_mul (Nat.factorial p : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
    have hp : |t| ^ p ≤ (Nat.factorial p : ℝ) * Real.exp |t| := by
      have h1 := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) p
      exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
    calc |t| ^ p * Real.exp (A * |t|)
        ≤ ((Nat.factorial p : ℝ) * Real.exp |t|) * Real.exp (A * |t|) := by
          gcongr
      _ = (Nat.factorial p : ℝ) * Real.exp ((A + 1) * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hg_int : Integrable (fun t : ℝ => (f' t - t * f t) * gaussianPDFReal 0 1 t) volume := by
    have hint_gr : Integrable (fun t : ℝ => f' t - t * f t) (gaussianReal 0 1) := by
      have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt
      have hf'_meas : Measurable f' := by
        have : f' = deriv f := funext fun t => (hf_deriv t).deriv.symm
        rw [this]; exact measurable_deriv f
      refine (((hint_fn 0).add (hint_fn 1)).const_mul C).mono'
        (hf'_meas.sub (measurable_id.mul hf_cont.measurable)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      have h1 := (hf_bound t).2
      have h2 := (hf_bound t).1
      calc |f' t - t * f t| ≤ |f' t| + |t * f t| := abs_sub _ _
        _ = |f' t| + |t| * |f t| := by rw [abs_mul]
        _ ≤ C * Real.exp (A * |t|) + |t| * (C * Real.exp (A * |t|)) := by gcongr
        _ = C * (|t| ^ 0 * Real.exp (A * |t|) + |t| ^ 1 * Real.exp (A * |t|)) := by
            simp only [pow_zero, one_mul, pow_one]; ring
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hint_gr
    refine hint_gr.congr (ae_of_all _ fun t => ?_)
    dsimp only; rw [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  let h : ℝ → ℝ := fun t => f t * gaussianPDFReal 0 1 t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h ((f' t - t * f t) * gaussianPDFReal 0 1 t) t := by
    intro t
    have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
      have heq : gaussianPDFReal 0 1 = fun x =>
          (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1)) := by
        ext x; simp [gaussianPDFReal]
      rw [heq]
      have hd1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * 1)) (-t) t := by
        have := (((hasDerivAt_id t).sub_const (0 : ℝ)).pow 2).neg.div_const (2 * (1 : ℝ))
        refine this.congr_deriv (by simp only [id_eq]; ring)
      refine ((hd1.exp).const_mul ((Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹)).congr_deriv ?_
      dsimp only [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]; ring
    refine ((hf_deriv t).mul hpdf).congr_deriv (by ring)
  have hh_tend : Filter.Tendsto h Filter.atTop (𝓝 0) ∧ Filter.Tendsto h Filter.atBot (𝓝 0) := by
    have h_lim : ∀ (l : Filter ℝ), Filter.Tendsto (fun t : ℝ => |t|) l Filter.atTop →
        Filter.Tendsto h l (𝓝 0) := by
      intro l hl
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h_dom : ∀ t : ℝ, |t| ≥ 2 * (A + 1) →
          ‖h t‖ ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|t|) := by
        intro t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
        have hpdf_eq : gaussianPDFReal 0 1 t =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|t| ^ 2 / 2) := by
          dsimp only [gaussianPDFReal]
          simp only [NNReal.coe_one, mul_one, sub_zero, sq_abs]
        rw [hpdf_eq]
        have hexp : A * |t| - |t| ^ 2 / 2 ≤ -|t| := by
          have h1 : (A + 1) * |t| ≤ |t| ^ 2 / 2 := by
            have : 0 ≤ |t| := abs_nonneg t
            nlinarith
          linarith
        calc |f t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|t| ^ 2 / 2))
            ≤ (C * Real.exp (A * |t|)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|t| ^ 2 / 2)) := by
              gcongr; exact (hf_bound t).1
          _ = C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (A * |t| - |t| ^ 2 / 2) := by
              rw [mul_assoc, mul_left_comm (Real.exp (A * |t|)) ((Real.sqrt (2 * Real.pi))⁻¹),
                ← Real.exp_add, sub_eq_add_neg]; ring
          _ ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|t|) := by gcongr
      have h_tend0 : Filter.Tendsto (fun t : ℝ => C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|t|))
          l (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hl)).const_mul
          (C * (Real.sqrt (2 * Real.pi))⁻¹)
        simpa using this
      refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg (h t)) ?_ h_tend0
      exact (hl.eventually_ge_atTop (2 * (A + 1))).mono fun t ht => h_dom t ht
    refine ⟨h_lim Filter.atTop (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun t ht => ht.trans (le_abs_self t)⟩),
      h_lim Filter.atBot (Filter.tendsto_atTop.mpr fun b => Filter.eventually_atBot.mpr
        ⟨-b, fun t ht => by linarith [neg_le_abs t]⟩)⟩
  have h_zero := integral_of_hasDerivAt_of_tendsto hh_deriv hg_int hh_tend.2 hh_tend.1
  simp only [sub_zero] at h_zero
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hint_f' : Integrable (fun t : ℝ => f' t * gaussianPDFReal 0 1 t) volume := by
    have hf'_meas : Measurable f' := by
      have : f' = deriv f := funext fun t => (hf_deriv t).deriv.symm
      rw [this]; exact measurable_deriv f
    have hgr : Integrable f' (gaussianReal 0 1) :=
      ((hint_fn 0).const_mul C).mono' hf'_meas.aestronglyMeasurable
        (ae_of_all _ fun t => by simpa using (hf_bound t).2)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hgr
    exact hgr.congr (ae_of_all _ fun t => by
      simp only [toReal_gaussianPDF, smul_eq_mul, mul_comm])
  have hint_tf : Integrable (fun t : ℝ => t * f t * gaussianPDFReal 0 1 t) volume := by
    have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt
    have hgr : Integrable (fun t : ℝ => t * f t) (gaussianReal 0 1) :=
      ((hint_fn 1).const_mul C).mono' (measurable_id.mul hf_cont.measurable).aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |t| * |f t| ≤ |t| * (C * Real.exp (A * |t|)) := by gcongr; exact (hf_bound t).1
            _ = C * (|t| ^ 1 * Real.exp (A * |t|)) := by rw [pow_one]; ring)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hgr
    exact hgr.congr (ae_of_all _ fun t => by
      simp only [toReal_gaussianPDF, smul_eq_mul, mul_comm])
  have h_sub : (fun t : ℝ => (f' t - t * f t) * gaussianPDFReal 0 1 t) =
      fun t => f' t * gaussianPDFReal 0 1 t - t * f t * gaussianPDFReal 0 1 t := by
    ext t; ring
  rw [h_sub, integral_sub hint_f' hint_tf] at h_zero
  simp_rw [smul_eq_mul]
  rw [show (∫ x, gaussianPDFReal 0 1 x * (x * f x)) = ∫ x, x * f x * gaussianPDFReal 0 1 x
    from integral_congr_ae (ae_of_all _ fun x => by ring),
    show (∫ x, gaussianPDFReal 0 1 x * f' x) = ∫ x, f' x * gaussianPDFReal 0 1 x
    from integral_congr_ae (ae_of_all _ fun x => by ring)]
  linarith

lemma integral_coord_mul_eq_integral_deriv_stdGaussian :
    ∀ {d : ℕ} (i : Fin d) (F dF : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable F → Measurable dF →
      (∀ w, HasDerivAt (fun s : ℝ => F (w + s • EuclideanSpace.basisFun (Fin d) ℝ i)) (dF w) 0) →
      (∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w, |F w| ≤ C * Real.exp (A * ‖w‖) ∧
        |dF w| ≤ C * Real.exp (A * ‖w‖)) →
      ∫ w, w.ofLp i * F w ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∫ w, dF w ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
  | 0, i, _, _, _, _, _, _ => i.elim0
  | n + 1, i, F, dF, hFm, hdFm, hderiv, ⟨C, A, hC, hA, hbound⟩ => by
      let μ1 : Fin (n + 1) → Measure ℝ := fun _ => gaussianReal 0 1
      let μ_rest : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      have he : MeasurePreserving e ((gaussianReal 0 1).prod μ_rest) (Measure.pi μ1) :=
        (measurePreserving_piFinSuccAbove μ1 i).symm
      have h_ins_add : ∀ (t s : ℝ) (y : Fin n → ℝ),
          WithLp.toLp 2 (Fin.insertNth i (t + s) y) =
            WithLp.toLp 2 (Fin.insertNth i t y) + s • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
        intro t s y
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hj : j = i
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
      have h_ins_norm : ∀ (t : ℝ) (y : Fin n → ℝ),
          ‖(WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y) :
              EuclideanSpace ℝ (Fin (n + 1)))‖ ≤
            |t| + ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := by
        intro t y
        have heq : (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y) :
              EuclideanSpace ℝ (Fin (n + 1))) =
            (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0 y) :
              EuclideanSpace ℝ (Fin (n + 1))) +
              t • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
          simpa using h_ins_add 0 t y
        rw [heq]
        calc ‖(WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0 y) :
                EuclideanSpace ℝ (Fin (n + 1))) +
                t • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i‖
            ≤ ‖(WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 0 y) :
                  EuclideanSpace ℝ (Fin (n + 1)))‖ +
                ‖t • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i‖ :=
              norm_add_le _ _
          _ = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ + |t| := by
              rw [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one]
              congr 1
              rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
              congr 1
              rw [Fin.sum_univ_succAbove (fun j => ‖Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) y j‖ ^ 2) i,
                Fin.insertNth_apply_same]
              simp [Fin.insertNth_apply_succAbove]
          _ = |t| + ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := add_comm _ _
      have hint1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          p.1 * F (WithLp.toLp 2 (Fin.insertNth i p.1 p.2))) ((gaussianReal 0 1).prod μ_rest) := by
        have h_std_int : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x.ofLp i * F x)
            (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
          have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x.ofLp i * F x) :=
            ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.mul hFm
          refine ((integrable_norm_pow_mul_exp_stdGaussian (n + 1) 1 A).const_mul C).mono'
            hm.aestronglyMeasurable ?_
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul]
          have hxi : |x.ofLp i| ≤ ‖x‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          have hFx := (hbound x).1
          calc |x.ofLp i| * |F x| ≤ ‖x‖ * (C * Real.exp (A * ‖x‖)) := by gcongr
            _ = C * (‖x‖ ^ 1 * Real.exp (A * ‖x‖)) := by rw [pow_one]; ring
        have h_pi_int : Integrable (fun z : Fin (n + 1) → ℝ => (WithLp.toLp 2 z).ofLp i * F (WithLp.toLp 2 z))
            (Measure.pi μ1) := by
          rw [← map_pi_eq_stdGaussian] at h_std_int
          exact (integrable_map_measure h_std_int.aestronglyMeasurable
            (PiLp.continuous_toLp 2 _).aemeasurable).mp h_std_int
        have h_e_int := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h_pi_int
        refine h_e_int.congr (ae_of_all _ fun p => ?_)
        dsimp only [Function.comp_def, e]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same]
      have hint2 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          dF (WithLp.toLp 2 (Fin.insertNth i p.1 p.2))) ((gaussianReal 0 1).prod μ_rest) := by
        have h_std_int : Integrable dF (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
          refine ((integrable_exp_mul_norm_stdGaussian (n + 1) A).const_mul C).mono'
            hdFm.aestronglyMeasurable ?_
          filter_upwards with x
          rw [Real.norm_eq_abs]
          exact (hbound x).2
        have h_pi_int : Integrable (fun z : Fin (n + 1) → ℝ => dF (WithLp.toLp 2 z)) (Measure.pi μ1) := by
          rw [← map_pi_eq_stdGaussian] at h_std_int
          exact (integrable_map_measure h_std_int.aestronglyMeasurable
            (PiLp.continuous_toLp 2 _).aemeasurable).mp h_std_int
        exact (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h_pi_int
      have h_lhs_eq : ∫ w, w.ofLp i * F w ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) =
          ∫ y : Fin n → ℝ, (∫ t : ℝ, t * F (WithLp.toLp 2 (Fin.insertNth i t y))
            ∂(gaussianReal 0 1)) ∂μ_rest := by
        rw [← map_pi_eq_stdGaussian,
          integral_map (f := fun w : EuclideanSpace ℝ (Fin (n + 1)) => w.ofLp i * F w)
            (PiLp.continuous_toLp 2 _).aemeasurable
            (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.mul hFm).aestronglyMeasurable]
        rw [← he.integral_comp']
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk]
        have h_eq' : (fun p : ℝ × (Fin n → ℝ) =>
            (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2)).ofLp i *
              F (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2))) =
            fun p => p.1 * F (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i p.1 p.2)) := by
          ext p
          simp only [Fin.insertNth_apply_same]
        rw [h_eq', integral_prod_symm _ hint1]
      have h_rhs_eq : ∫ w, dF w ∂(stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) =
          ∫ y : Fin n → ℝ, (∫ t : ℝ, dF (WithLp.toLp 2 (Fin.insertNth i t y))
            ∂(gaussianReal 0 1)) ∂μ_rest := by
        rw [← map_pi_eq_stdGaussian, integral_map (f := dF)
          (PiLp.continuous_toLp 2 _).aemeasurable hdFm.aestronglyMeasurable]
        rw [← he.integral_comp']
        exact integral_prod_symm _ hint2
      rw [h_lhs_eq, h_rhs_eq]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      change ∫ t : ℝ, t * F (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y))
          ∂(gaussianReal 0 1) =
        ∫ t : ℝ, dF (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y)) ∂(gaussianReal 0 1)
      refine integral_mul_deriv_gaussianReal
        (f := fun t => F (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y)))
        (f' := fun t => dF (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y)))
        (C := C * Real.exp (A * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖))
        (A := A)
        (fun t => ?_) (mul_nonneg hC (Real.exp_pos _).le) hA (fun t => ?_)
      · have h1 := hderiv (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y))
        have h2 := h1.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
        simp only [id_eq, mul_one] at h2
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        dsimp only [Function.comp_def]
        rw [← h_ins_add t (s - t) y]
        congr 2; ring
      · have h_bd := hbound (WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y))
        have hn := h_ins_norm t y
        have h_exp : Real.exp (A * ‖WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y)‖) ≤
            Real.exp (A * ‖WithLp.toLp 2 y‖) * Real.exp (A * |t|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          linarith [mul_le_mul_of_nonneg_left hn hA]
        refine ⟨(h_bd.1.trans (mul_le_mul_of_nonneg_left h_exp hC)).trans_eq (by ring),
          (h_bd.2.trans (mul_le_mul_of_nonneg_left h_exp hC)).trans_eq (by ring)⟩

lemma integral_eval_mul_stdGaussian {d : ℕ} (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), z.ofLp i * z.ofLp j ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      if i = j then 1 else 0 := by
  have hcov := covariance_eval_multivariateGaussian (ι := Fin d) (μ := 0)
    (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one i j
  rw [multivariateGaussian_zero_one] at hcov
  have hmean : ∀ k : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), z.ofLp k ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
    intro k
    simpa [EuclideanSpace.proj] using
      integral_strongDual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (EuclideanSpace.proj k)
  have hmem : ∀ k : Fin d, MemLp (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp k) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun k =>
    IsGaussian.memLp_dual (stdGaussian _) (EuclideanSpace.proj k) 2 (by norm_num)
  rw [covariance_eq_sub (hmem i) (hmem j), hmean i, hmean j, mul_zero, sub_zero] at hcov
  simpa [Matrix.one_apply] using hcov

lemma taylor_order2_01 {g g' g'' g''' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' s) s)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g'' (g''' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g''' s| ≤ M) :
    |g 1 - g 0 - g' 0 - (1 / 2) * g'' 0| ≤ M := by
  let R : ℝ → ℝ := fun s => g s - g 0 - s * g' 0 - (s ^ 2 / 2) * g'' 0
  let R' : ℝ → ℝ := fun s => g' s - g' 0 - s * g'' 0
  let R'' : ℝ → ℝ := fun s => g'' s - g'' 0
  have hR''_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖R'' s‖ ≤ M := by
    intro s hs
    have hd := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (h3 t ht).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hb t (Set.Ico_subset_Icc_self ht)) s hs
    rw [Real.norm_eq_abs, sub_zero] at hd
    exact hd.trans (mul_le_of_le_one_right hM (by simpa using hs.2))
  have hR'_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖R' s‖ ≤ M := by
    intro s hs
    have hR'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R' (R'' t) t := by
      intro t ht
      have hd := ((h2 t ht).sub_const (g' 0)).sub ((hasDerivAt_id t).mul_const (g'' 0))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by dsimp only [R'']; simp only [one_mul])
    have hd := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hR'_deriv t ht).hasDerivWithinAt)
      (fun t ht => hR''_bd t (Set.Ico_subset_Icc_self ht)) s hs
    have hR'0 : R' 0 = 0 := by simp [R']
    rw [hR'0, sub_zero] at hd
    exact hd.trans (mul_le_of_le_one_right hM (by simpa using hs.2))
  have hR_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R' t) t := by
    intro t ht
    have hd := (((h1 t ht).sub_const (g 0)).sub ((hasDerivAt_id t).mul_const (g' 0))).sub
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (g'' 0))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    dsimp only [R']; ring
  have hd := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hR_deriv t ht).hasDerivWithinAt)
    (fun t ht => hR'_bd t (Set.Ico_subset_Icc_self ht))
  have hR0 : R 0 = 0 := by simp [R]
  rw [hR0, sub_zero, Real.norm_eq_abs] at hd
  simpa only [R, one_pow, one_div, one_mul] using hd

lemma mvt_order1_step {f f' f'' : ℝ → ℝ} {t0 t1 M : ℝ} (ht : t0 ≤ t1) (hM : 0 ≤ M)
    (h1 : ∀ s ∈ Set.Icc t0 t1, HasDerivAt f (f' s) s)
    (h2 : ∀ s ∈ Set.Icc t0 t1, HasDerivAt f' (f'' s) s)
    (hb : ∀ s ∈ Set.Icc t0 t1, |f'' s| ≤ M) :
    |f t1 - f t0 - (t1 - t0) * f' t1| ≤ M * (t1 - t0) ^ 2 := by
  let r : ℝ → ℝ := fun s => f s - f t1 - (s - t1) * f' t1
  let r' : ℝ → ℝ := fun s => f' s - f' t1
  have hr_deriv : ∀ s ∈ Set.Icc t0 t1, HasDerivAt r (r' s) s := by
    intro s hs
    have hd := ((h1 s hs).sub_const (f t1)).sub (((hasDerivAt_id s).sub_const t1).mul_const (f' t1))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    dsimp only [r']; simp only [one_mul]
  have hr'_bd : ∀ s ∈ Set.Icc t0 t1, ‖r' s‖ ≤ M * (t1 - t0) := by
    intro s hs
    have h2' : ∀ x ∈ Set.Icc s t1, HasDerivWithinAt f' (f'' x) (Set.Icc s t1) x :=
      fun x hx => (h2 x ⟨le_trans hs.1 hx.1, hx.2⟩).hasDerivWithinAt
    have hb' : ∀ x ∈ Set.Ico s t1, ‖f'' x‖ ≤ M :=
      fun x hx => by simpa only [Real.norm_eq_abs] using hb x ⟨le_trans hs.1 hx.1, hx.2.le⟩
    have hd := norm_image_sub_le_of_norm_deriv_le_segment' h2' hb' t1 ⟨hs.2, le_rfl⟩
    rw [norm_sub_rev, Real.norm_eq_abs] at hd
    have hst : t1 - s ≤ t1 - t0 := by linarith [hs.1]
    exact hd.trans (mul_le_mul_of_nonneg_left hst hM)
  have hmv1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := t0) (b := t1)
    (fun s hs => (hr_deriv s hs).hasDerivWithinAt) (fun s hs => hr'_bd s (Set.Ico_subset_Icc_self hs))
    t1 ⟨ht, le_rfl⟩
  have hr1 : r t1 = 0 := by simp [r]
  rw [hr1, zero_sub, norm_neg, Real.norm_eq_abs] at hmv1
  have hr0_eq : |r t0| = |f t1 - f t0 - (t1 - t0) * f' t1| := by
    rw [← abs_neg]
    congr 1; simp only [r]; ring
  rw [hr0_eq] at hmv1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht), sq] using
    hmv1.trans_eq (by ring)

/-! #### Value function vLam / uLam and Discrete Boue-Dupuis -/

noncomputable def vLam {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, Real.exp (lam * ψ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

noncomputable def uLam {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / lam) * Real.log (vLam ψ lam t x)

lemma integrable_exp_mul_lip_stdGaussian {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) (c s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) => Real.exp (c * ψ (x + s • w)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ((integrable_exp_mul_norm_stdGaussian d (|c| * K * |s|)).const_mul
    (Real.exp (|c| * K * (1 + ‖x‖)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |c * ψ (x + s • w)| ≤ |c| * K * (1 + ‖x‖ + |s| * ‖w‖) := by
    rw [abs_mul]
    calc |c| * |ψ (x + s • w)| ≤ |c| * (K * (1 + ‖x + s • w‖)) :=
          mul_le_mul_of_nonneg_left (hlin _) (abs_nonneg c)
      _ ≤ |c| * (K * (1 + ‖x‖ + |s| * ‖w‖)) := by
          rw [add_assoc (1 : ℝ)]
          gcongr
          calc ‖x + s • w‖ ≤ ‖x‖ + ‖s • w‖ := norm_add_le _ _
            _ = ‖x‖ + |s| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |c| * K * (1 + ‖x‖ + |s| * ‖w‖) := by ring
  exact (le_abs_self _).trans (h1.trans_eq (by ring))

lemma vLam_pos {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) (lam t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < vLam ψ lam t x := by
  unfold vLam
  exact integral_exp_pos (integrable_exp_mul_lip_stdGaussian hψc hK hlin lam (Real.sqrt (1 - t)) x)

lemma uLam_lipschitz {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |uLam ψ lam t x - uLam ψ lam t y| ≤ K * ‖x - y‖ := by
  have h_le : ∀ a b : EuclideanSpace ℝ (Fin d), uLam ψ lam t a - uLam ψ lam t b ≤ K * ‖a - b‖ := by
    intro a b
    have hva := vLam_pos hψc hK hlin lam t a
    have hvb := vLam_pos hψc hK hlin lam t b
    have hinta := integrable_exp_mul_lip_stdGaussian hψc hK hlin lam (Real.sqrt (1 - t)) a
    have hintb := integrable_exp_mul_lip_stdGaussian hψc hK hlin lam (Real.sqrt (1 - t)) b
    have hv_le : vLam ψ lam t a ≤ Real.exp (lam * K * ‖a - b‖) * vLam ψ lam t b := by
      unfold vLam
      rw [← integral_const_mul]
      refine integral_mono hinta (hintb.const_mul _) fun w => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hl := (abs_le.mp (hlip (a + Real.sqrt (1 - t) • w) (b + Real.sqrt (1 - t) • w))).2
      simp only [add_sub_add_right_eq_sub] at hl
      nlinarith
    have hlog := Real.log_le_log hva hv_le
    rw [Real.log_mul (Real.exp_pos _).ne' hvb.ne', Real.log_exp] at hlog
    unfold uLam
    rw [one_div, ← mul_sub, inv_mul_le_iff₀ hlam]
    linarith
  rw [abs_sub_le_iff]
  exact ⟨h_le x y, (h_le y x).trans_eq (by rw [norm_sub_rev])⟩

lemma uLam_linear_growth {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |uLam ψ lam t x| ≤ C * (1 + ‖x‖) := by
  have hint_n : Integrable (fun w : EuclideanSpace ℝ (Fin d) => ‖w‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) => Real.exp (lam * K * ‖w‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_exp_mul_norm_stdGaussian d (lam * K)
  set E1 := ∫ w : EuclideanSpace ℝ (Fin d), Real.exp (lam * K * ‖w‖) ∂(stdGaussian _)
  have hE1_ge : 1 ≤ E1 := by
    have : (1 : ℝ) = ∫ w : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(stdGaussian _) := by simp
    rw [this]
    refine integral_mono (integrable_const _) hint_exp fun w => ?_
    exact Real.one_le_exp (by positivity)
  set C0 := K + (1 / lam) * Real.log E1 + |ψ 0| + K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _)
  have hC0 : 0 ≤ C0 := by
    have h1 : 0 ≤ Real.log E1 := Real.log_nonneg hE1_ge
    have h2 : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _) :=
      integral_nonneg fun w => norm_nonneg w
    positivity
  refine ⟨C0, hC0, fun t ht x => ?_⟩
  have h_diff := uLam_lipschitz hψc hK hlip hlin hlam t x 0
  rw [sub_zero] at h_diff
  have hu0 : |uLam ψ lam t 0| ≤ (1 / lam) * Real.log E1 + |ψ 0| +
      K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _) := by
    have hv0 := vLam_pos hψc hK hlin lam t 0
    have hs_le : Real.sqrt (1 - t) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [ht.1]
    have h_ub : vLam ψ lam t 0 ≤ Real.exp (lam * |ψ 0|) * E1 := by
      unfold vLam
      rw [← integral_const_mul]
      refine integral_mono (integrable_exp_mul_lip_stdGaussian hψc hK hlin lam _ 0)
        (hint_exp.const_mul _) fun w => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hψ := hlip (0 + Real.sqrt (1 - t) • w) 0
      rw [zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hψ
      have hψ1 : ψ (Real.sqrt (1 - t) • w) - ψ 0 ≤ K * (Real.sqrt (1 - t) * ‖w‖) := (abs_le.mp hψ).2
      have hψ2 : ψ 0 ≤ |ψ 0| := le_abs_self (ψ 0)
      have h_s : K * (Real.sqrt (1 - t) * ‖w‖) ≤ K * ‖w‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg w) hs_le) hK
      have h_lin : ψ (0 + Real.sqrt (1 - t) • w) ≤ |ψ 0| + K * ‖w‖ := by rw [zero_add]; linarith
      exact (mul_le_mul_of_nonneg_left h_lin hlam.le).trans_eq (by ring)
    have h_ub_u : uLam ψ lam t 0 ≤ (1 / lam) * Real.log E1 + |ψ 0| := by
      have hlog := Real.log_le_log hv0 h_ub
      rw [Real.log_mul (Real.exp_pos _).ne' (lt_of_lt_of_le zero_lt_one hE1_ge).ne', Real.log_exp] at hlog
      unfold uLam
      have hlog2 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / lam)
      rw [mul_add, one_div, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hlog2
      simpa only [one_div, add_comm |ψ 0|] using hlog2
    have hint_lin : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
        lam * ψ (0 + Real.sqrt (1 - t) • w)) (stdGaussian _) := by
      refine ((hint_n.const_mul K).add (integrable_const |ψ 0|)).const_mul lam |>.mono'
        ((hψc.comp (continuous_add_smul 0 (Real.sqrt (1 - t)))).const_mul lam).aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
      have hψ := hlip (0 + Real.sqrt (1 - t) • w) 0
      rw [zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hψ
      have h1 : |ψ (Real.sqrt (1 - t) • w)| ≤ K * ‖w‖ + |ψ 0| := by
        have hψ2 : |ψ (Real.sqrt (1 - t) • w) - ψ 0| ≤ K * ‖w‖ := by
          refine hψ.trans ?_; gcongr; exact mul_le_of_le_one_left (norm_nonneg w) hs_le
        linarith [abs_sub_abs_le_abs_sub (ψ (Real.sqrt (1 - t) • w)) (ψ 0)]
      simpa [zero_add] using mul_le_mul_of_nonneg_left h1 hlam.le
    have hj : Real.exp (∫ w : EuclideanSpace ℝ (Fin d), lam * ψ (0 + Real.sqrt (1 - t) • w) ∂(stdGaussian _)) ≤
        ∫ w : EuclideanSpace ℝ (Fin d), Real.exp (lam * ψ (0 + Real.sqrt (1 - t) • w)) ∂(stdGaussian _) :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => Set.mem_univ _) hint_lin
        (integrable_exp_mul_lip_stdGaussian hψc hK hlin lam (Real.sqrt (1 - t)) 0)
    have h_int_lb : -(lam * |ψ 0| + lam * K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _)) ≤
        ∫ w : EuclideanSpace ℝ (Fin d), lam * ψ (0 + Real.sqrt (1 - t) • w) ∂(stdGaussian _) := by
      have h_eq : -(lam * |ψ 0| + lam * K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _)) =
          ∫ w : EuclideanSpace ℝ (Fin d), (-(lam * |ψ 0|) - (lam * K) * ‖w‖) ∂(stdGaussian _) := by
        rw [integral_sub (integrable_const _) (hint_n.const_mul _), integral_const,
          integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
        ring
      rw [h_eq]
      refine integral_mono ((integrable_const _).sub (hint_n.const_mul _)) hint_lin fun w => ?_
      have hψ := hlip (0 + Real.sqrt (1 - t) • w) 0
      rw [zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hψ
      have h2 := (abs_le.mp hψ).1
      have h3 : -|ψ 0| ≤ ψ 0 := neg_abs_le (ψ 0)
      have h_s : K * (Real.sqrt (1 - t) * ‖w‖) ≤ K * ‖w‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg w) hs_le) hK
      have h_w_le : -|ψ 0| - K * ‖w‖ ≤ ψ (0 + Real.sqrt (1 - t) • w) := by
        rw [zero_add]; linarith
      exact (mul_le_mul_of_nonneg_left h_w_le hlam.le).trans_eq' (by ring)
    have h_lb_u : -(|ψ 0| + K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _)) ≤ uLam ψ lam t 0 := by
      have hlog := Real.log_le_log (Real.exp_pos _) hj
      rw [Real.log_exp] at hlog
      have h_fin : -(lam * |ψ 0| + lam * K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _)) ≤
          Real.log (vLam ψ lam t 0) := h_int_lb.trans hlog
      unfold uLam
      rw [one_div, le_inv_mul_iff₀ hlam]
      linarith
    rw [abs_le]
    have hlogE1_nn : 0 ≤ (1 / lam) * Real.log E1 := mul_nonneg (by positivity) (Real.log_nonneg hE1_ge)
    have hint_nn : 0 ≤ K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _) :=
      mul_nonneg hK (integral_nonneg fun _ => norm_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have h1x : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  calc |uLam ψ lam t x| ≤ |uLam ψ lam t x - uLam ψ lam t 0| + |uLam ψ lam t 0| := by
        simpa using abs_add_le (uLam ψ lam t x - uLam ψ lam t 0) (uLam ψ lam t 0)
    _ ≤ K * ‖x‖ + ((1 / lam) * Real.log E1 + |ψ 0| +
          K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _)) := by gcongr
    _ ≤ C0 * (1 + ‖x‖) := by
        have : ‖x‖ ≤ 1 + ‖x‖ := le_add_of_nonneg_left zero_le_one
        have hlogE1_nn : 0 ≤ (1 / lam) * Real.log E1 := mul_nonneg (by positivity) (Real.log_nonneg hE1_ge)
        have hint_nn : 0 ≤ K * ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ∂(stdGaussian _) :=
          mul_nonneg hK (integral_nonneg fun _ => norm_nonneg _)
        nlinarith [abs_nonneg (ψ 0)]

lemma uLam_conv_step {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) {lam : ℝ} (hlam : 0 < lam)
    {t0 t1 : ℝ} (ht01 : t0 ≤ t1) (ht1 : t1 ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    uLam ψ lam t0 x = (1 / lam) * Real.log (∫ z : EuclideanSpace ℝ (Fin d),
      Real.exp (lam * uLam ψ lam t1 (x + Real.sqrt (t1 - t0) • z)) ∂(stdGaussian _)) := by
  unfold uLam
  congr 1
  have hexp_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      Real.exp (lam * ((1 / lam) * Real.log (vLam ψ lam t1 (x + Real.sqrt (t1 - t0) • z)))) =
        vLam ψ lam t1 (x + Real.sqrt (t1 - t0) • z) := by
    intro z
    rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul,
      Real.exp_log (vLam_pos hψc hK hlin lam t1 _)]
  simp_rw [hexp_eq, vLam]
  have h_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Real.exp (lam * ψ (x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2)))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    refine ((Integrable.mul_prod
      (integrable_exp_mul_norm_stdGaussian d (lam * K * Real.sqrt (t1 - t0)))
      (integrable_exp_mul_norm_stdGaussian d (lam * K * Real.sqrt (1 - t1)))).const_mul
      (Real.exp (lam * K * (1 + ‖x‖)))).mono'
      (Real.continuous_exp.comp (((hψc.comp ((continuous_const.add
        (continuous_fst.const_smul (Real.sqrt (t1 - t0)))).add
        (continuous_snd.const_smul (Real.sqrt (1 - t1)))))).const_mul lam)).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn : ‖x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2‖ ≤
        ‖x‖ + Real.sqrt (t1 - t0) * ‖p.1‖ + Real.sqrt (1 - t1) * ‖p.2‖ := by
      calc ‖x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2‖
          ≤ ‖x + Real.sqrt (t1 - t0) • p.1‖ + ‖Real.sqrt (1 - t1) • p.2‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖Real.sqrt (t1 - t0) • p.1‖ + ‖Real.sqrt (1 - t1) • p.2‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖x‖ + Real.sqrt (t1 - t0) * ‖p.1‖ + Real.sqrt (1 - t1) * ‖p.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := (abs_le.mp (hlin (x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2))).2
    have h2 : lam * ψ (x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2) ≤
        lam * K * (1 + ‖x‖ + Real.sqrt (t1 - t0) * ‖p.1‖ + Real.sqrt (1 - t1) * ‖p.2‖) := by
      have h_le : 1 + ‖x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2‖ ≤
          1 + (‖x‖ + Real.sqrt (t1 - t0) * ‖p.1‖ + Real.sqrt (1 - t1) * ‖p.2‖) := by
        gcongr
      calc lam * ψ (x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2)
          ≤ lam * (K * (1 + ‖x + Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2‖)) :=
            mul_le_mul_of_nonneg_left h1 hlam.le
        _ ≤ lam * (K * (1 + (‖x‖ + Real.sqrt (t1 - t0) * ‖p.1‖ + Real.sqrt (1 - t1) * ‖p.2‖))) := by
            gcongr
        _ = lam * K * (1 + ‖x‖ + Real.sqrt (t1 - t0) * ‖p.1‖ + Real.sqrt (1 - t1) * ‖p.2‖) := by ring
    linarith
  have h_eq1 : (∫ z1 : EuclideanSpace ℝ (Fin d), (∫ z2 : EuclideanSpace ℝ (Fin d),
      Real.exp (lam * ψ (x + Real.sqrt (t1 - t0) • z1 + Real.sqrt (1 - t1) • z2))
      ∂(stdGaussian _)) ∂(stdGaussian _)) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp (lam * ψ (x + (Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2)))
        ∂((stdGaussian _).prod (stdGaussian _)) := by
    rw [← integral_prod _ h_prod_int]
    simp_rw [add_assoc]
  have h_eq2 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (lam * ψ (x + (Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2)))
      ∂((stdGaussian _).prod (stdGaussian _)) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        Real.exp (lam * ψ (x + Real.sqrt (Real.sqrt (t1 - t0) ^ 2 + Real.sqrt (1 - t1) ^ 2) • w))
        ∂(stdGaussian _) := by
    have hconv := stdGaussian_conv_smul (d := d) (Real.sqrt (t1 - t0)) (Real.sqrt (1 - t1))
    have h_c_w : Continuous (fun w : EuclideanSpace ℝ (Fin d) => Real.exp (lam * ψ (x + w))) :=
      Real.continuous_exp.comp ((hψc.comp (continuous_const.add continuous_id)).const_mul lam)
    have hl := integral_map (μ := (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian _))
      (φ := fun p => Real.sqrt (t1 - t0) • p.1 + Real.sqrt (1 - t1) • p.2)
      (f := fun w => Real.exp (lam * ψ (x + w)))
      ((continuous_fst.const_smul (Real.sqrt (t1 - t0))).add
        (continuous_snd.const_smul (Real.sqrt (1 - t1)))).aemeasurable
      h_c_w.aestronglyMeasurable
    have hr := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (φ := fun z => Real.sqrt (Real.sqrt (t1 - t0) ^ 2 + Real.sqrt (1 - t1) ^ 2) • z)
      (f := fun w => Real.exp (lam * ψ (x + w)))
      ((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z)).const_smul
        (Real.sqrt (Real.sqrt (t1 - t0) ^ 2 + Real.sqrt (1 - t1) ^ 2))).aemeasurable
      h_c_w.aestronglyMeasurable
    rw [← hl, hconv, hr]
  rw [show (fun z1 => ∫ z2, Real.exp (lam * ψ (x + Real.sqrt (t1 - t0) • z1 + Real.sqrt (1 - t1) • z2))
      ∂(stdGaussian _)) = fun z1 => ∫ z2, Real.exp (lam * ψ (x + Real.sqrt (t1 - t0) • z1 + Real.sqrt (1 - t1) • z2))
      ∂(stdGaussian _) from rfl]
  rw [h_eq1, h_eq2]
  congr 2; ext w
  rw [Real.sq_sqrt (sub_nonneg.mpr ht01), Real.sq_sqrt (sub_nonneg.mpr ht1)]
  congr 3; ring

lemma one_step_cameron_martin_jensen {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hWc : Continuous W) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hWlin : ∀ y, |W y| ≤ C_W * (1 + ‖y‖))
    {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (∫ z : EuclideanSpace ℝ (Fin d),
        W (x + (1 / Real.sqrt N) • z + (lam / N) • v) ∂(stdGaussian _)) -
      (lam / (2 * N)) * ‖v‖ ^ 2 ≤
      (1 / lam) * Real.log (∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (lam * W (x + (1 / Real.sqrt N) • z)) ∂(stdGaussian _)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set w : EuclideanSpace ℝ (Fin d) := (lam / Real.sqrt N) • v
  have hw_sq : ‖w‖ ^ 2 = lam ^ 2 / N * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hN_pos.le]
  have hshift : ∀ z : EuclideanSpace ℝ (Fin d),
      x + (1 / Real.sqrt N) • (z + w) = x + (1 / Real.sqrt N) • z + (lam / N) • v := by
    intro z
    rw [smul_add, ← add_assoc]
    congr 1
    simp only [w, smul_smul]
    congr 1
    field_simp [hsN_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]
  have h_cm : ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (lam * W (x + (1 / Real.sqrt N) • y))
      ∂(stdGaussian _) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) - ⟪z, w⟫ - ‖w‖ ^ 2 / 2)
        ∂(stdGaussian _) := by
    let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
      Real.exp (lam * W (x + (1 / Real.sqrt N) • y) - ⟪y, w⟫ + ‖w‖ ^ 2 / 2)
    have hmap_w := stdGaussian_map_add w
    have hGc : Continuous G :=
      Real.continuous_exp.comp
        ((((hWc.comp (continuous_add_smul x (1 / Real.sqrt N))).const_mul lam).sub
          ((continuous_id : Continuous (fun y : EuclideanSpace ℝ (Fin d) => y)).inner
            continuous_const)).add continuous_const)
    have h_dens_m : Measurable (fun z : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (Real.exp (⟪z, w⟫ - ‖w‖ ^ 2 / 2))) :=
      (Real.continuous_exp.comp
        (((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z)).inner
          continuous_const).sub continuous_const)).measurable.ennreal_ofReal
    have h2 := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (φ := fun z => w + z) (f := G) (continuous_const.add continuous_id).aemeasurable
      hGc.aestronglyMeasurable
    rw [hmap_w, integral_withDensity_eq_integral_toReal_smul h_dens_m
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
    have h_rhs : ∫ y : EuclideanSpace ℝ (Fin d),
        (ENNReal.ofReal (Real.exp (⟪y, w⟫ - ‖w‖ ^ 2 / 2))).toReal • G y ∂(stdGaussian _) =
        ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (lam * W (x + (1 / Real.sqrt N) • y))
          ∂(stdGaussian _) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [G]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
      congr 1; ring
    have h_lhs : ∫ z : EuclideanSpace ℝ (Fin d), G (w + z) ∂(stdGaussian _) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          Real.exp (lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) - ⟪z, w⟫ - ‖w‖ ^ 2 / 2)
          ∂(stdGaussian _) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [G]
      rw [add_comm w z, hshift z, inner_add_left, real_inner_self_eq_norm_sq]
      congr 1; ring
    rw [← h_rhs, h2, h_lhs]
  have hint_exp_W : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      Real.exp (lam * W (x + (1 / Real.sqrt N) • y))) (stdGaussian _) :=
    integrable_exp_mul_lip_stdGaussian hWc hCW hWlin lam (1 / Real.sqrt N) x
  have hint_exp_tilted : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.exp (lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) - ⟪z, w⟫ - ‖w‖ ^ 2 / 2))
      (stdGaussian _) := by
    refine ((integrable_exp_mul_norm_stdGaussian d (lam * C_W * (1 / Real.sqrt N) + ‖w‖)).const_mul
      (Real.exp (lam * C_W * (1 + ‖x‖ + (lam / N) * ‖v‖)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hWlin (x + (1 / Real.sqrt N) • z + (lam / N) • v))).2
    have hn : ‖x + (1 / Real.sqrt N) • z + (lam / N) • v‖ ≤
        ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * ‖v‖ := by
      calc ‖x + (1 / Real.sqrt N) • z + (lam / N) • v‖
          ≤ ‖x + (1 / Real.sqrt N) • z‖ + ‖(lam / N) • v‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(lam / N) • v‖ := by gcongr; exact norm_add_le _ _
        _ = ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]
    have hcs : -⟪z, w⟫ ≤ ‖w‖ * ‖z‖ := by
      calc -⟪z, w⟫ ≤ |⟪z, w⟫| := neg_le_abs _
        _ ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
        _ = ‖w‖ * ‖z‖ := mul_comm _ _
    have h2 : lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) ≤
        lam * C_W * (1 + ‖x‖ + (lam / N) * ‖v‖) + lam * C_W * (1 / Real.sqrt N) * ‖z‖ := by
      have : lam * C_W * (1 + ‖x + (1 / Real.sqrt N) • z + (lam / N) • v‖) ≤
          lam * C_W * (1 + (‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * ‖v‖)) := by gcongr
      linarith [mul_le_mul_of_nonneg_left h1 hlam.le]
    linarith [sq_nonneg ‖w‖]
  have hint_W_shift : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      W (x + (1 / Real.sqrt N) • z + (lam / N) • v)) (stdGaussian _) := by
    have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
      simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
    refine ((hint_n.const_mul (C_W * (1 / Real.sqrt N))).add
      (integrable_const (C_W * (1 + ‖x‖ + (lam / N) * ‖v‖)))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hn : ‖x + (1 / Real.sqrt N) • z + (lam / N) • v‖ ≤
        ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * ‖v‖ := by
      calc ‖x + (1 / Real.sqrt N) • z + (lam / N) • v‖
          ≤ ‖x + (1 / Real.sqrt N) • z‖ + ‖(lam / N) • v‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(lam / N) • v‖ := by gcongr; exact norm_add_le _ _
        _ = ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]
    calc |W (x + (1 / Real.sqrt N) • z + (lam / N) • v)|
        ≤ C_W * (1 + ‖x + (1 / Real.sqrt N) • z + (lam / N) • v‖) := hWlin _
      _ ≤ C_W * (1 + (‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * ‖v‖)) := by gcongr
      _ = C_W * (1 / Real.sqrt N) * ‖z‖ + C_W * (1 + ‖x‖ + (lam / N) * ‖v‖) := by ring
  have hint_inner : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪z, w⟫) (stdGaussian _) :=
    (IsGaussian.memLp_dual (stdGaussian _) (innerSL ℝ w) 1 (by norm_num)).integrable le_rfl |>.congr
      (ae_of_all _ fun z => by simp [real_inner_comm])
  have hint_in : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) - ⟪z, w⟫ - ‖w‖ ^ 2 / 2)
      (stdGaussian _) :=
    ((hint_W_shift.const_mul lam).sub hint_inner).sub (integrable_const _)
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hint_in hint_exp_tilted
  rw [← h_cm] at hj
  have h_eval_in : ∫ z : EuclideanSpace ℝ (Fin d),
      (lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) - ⟪z, w⟫ - ‖w‖ ^ 2 / 2) ∂(stdGaussian _) =
      lam * (∫ z : EuclideanSpace ℝ (Fin d),
        W (x + (1 / Real.sqrt N) • z + (lam / N) • v) ∂(stdGaussian _)) -
        lam ^ 2 / (2 * N) * ‖v‖ ^ 2 := by
    rw [integral_sub
        (f := fun z => lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v) - ⟪z, w⟫)
        (g := fun _ => ‖w‖ ^ 2 / 2)
        ((hint_W_shift.const_mul lam).sub hint_inner) (integrable_const _),
      integral_sub
        (f := fun z => lam * W (x + (1 / Real.sqrt N) • z + (lam / N) • v))
        (g := fun z => ⟪z, w⟫)
        (hint_W_shift.const_mul lam) hint_inner,
      integral_const_mul, integral_const]
    have h0 : ∫ z : EuclideanSpace ℝ (Fin d), ⟪z, w⟫ ∂(stdGaussian _) = 0 := by
      simpa [real_inner_comm] using
        integral_strongDual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (innerSL ℝ w)
    rw [h0, sub_zero, hw_sq]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [h_eval_in] at hj
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp] at hlog
  have hlog_div := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / lam)
  have h_lhs_eq : (1 / lam) * (lam * (∫ z : EuclideanSpace ℝ (Fin d),
      W (x + (1 / Real.sqrt N) • z + (lam / N) • v) ∂(stdGaussian _)) -
      lam ^ 2 / (2 * N) * ‖v‖ ^ 2) =
      (∫ z : EuclideanSpace ℝ (Fin d),
        W (x + (1 / Real.sqrt N) • z + (lam / N) • v) ∂(stdGaussian _)) -
      (lam / (2 * N)) * ‖v‖ ^ 2 := by
    field_simp [hlam.ne']
  linarith

noncomputable def evalBranch {d : ℕ} (N : ℕ) (v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, _, x, s => ψ (x + (lam - 1) • s)
  | m + 1, k, x, s =>
      let v := v_fun k x
      (∫ z : EuclideanSpace ℝ (Fin d),
        evalBranch N v_fun ψ lam m (k + 1)
          (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v) (s + (1 / N : ℝ) • v)
        ∂(stdGaussian _)) - (lam / (2 * N : ℝ)) * ‖v‖ ^ 2

lemma evalBranch_continuous_and_growth {d : ℕ} (N : ℕ)
    (v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_cont : ∀ k, Continuous (v_fun k))
    {C_v : ℝ} (hCv : 0 ≤ C_v) (hv_bd : ∀ k x, ‖v_fun k x‖ ≤ C_v)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψc : Continuous ψ)
    {K : ℝ} (hK : 0 ≤ K) (_hlip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) (lam : ℝ) :
    ∀ m k : ℕ,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        evalBranch N v_fun ψ lam m k p.1 p.2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x s, |evalBranch N v_fun ψ lam m k x s| ≤ C * (1 + ‖x‖ + ‖s‖)) := by
  intro m
  induction m with
  | zero =>
      intro k
      refine ⟨hψc.comp (continuous_fst.add (continuous_snd.const_smul (lam - 1))),
        K * (1 + |lam - 1|), by positivity, fun x s => ?_⟩
      have hn : ‖x + (lam - 1) • s‖ ≤ ‖x‖ + |lam - 1| * ‖s‖ := by
        calc ‖x + (lam - 1) • s‖ ≤ ‖x‖ + ‖(lam - 1) • s‖ := norm_add_le _ _
          _ = ‖x‖ + |lam - 1| * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs]
      calc |ψ (x + (lam - 1) • s)| ≤ K * (1 + ‖x + (lam - 1) • s‖) := hlin _
        _ ≤ K * (1 + ‖x‖ + |lam - 1| * ‖s‖) := by rw [add_assoc (1 : ℝ)]; gcongr
        _ ≤ K * (1 + |lam - 1|) * (1 + ‖x‖ + ‖s‖) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hK
            nlinarith [norm_nonneg x, norm_nonneg s, abs_nonneg (lam - 1),
              mul_nonneg (abs_nonneg (lam - 1)) (norm_nonneg x)]
  | succ m ih =>
      intro k
      obtain ⟨h_cont, C, hC, h_bd⟩ := ih (k + 1)
      have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
        simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
      have h_cont_p : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
            evalBranch N v_fun ψ lam m (k + 1)
              (p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1)
              (p.2 + (1 / N : ℝ) • v_fun k p.1)) := by
        intro p
        have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
            p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1) :=
          (((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z)).const_smul
            (1 / Real.sqrt N)).const_add p.1).add continuous_const
        exact h_cont.comp (hc1.prodMk continuous_const)
      have h_cont_int : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ∫ z : EuclideanSpace ℝ (Fin d),
            evalBranch N v_fun ψ lam m (k + 1)
              (p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1)
              (p.2 + (1 / N : ℝ) • v_fun k p.1) ∂(stdGaussian _)) := by
        refine continuous_iff_continuousAt.mpr fun p0 => ?_
        have h_cont_z : ∀ z : EuclideanSpace ℝ (Fin d),
            Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
              evalBranch N v_fun ψ lam m (k + 1)
                (p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1)
                (p.2 + (1 / N : ℝ) • v_fun k p.1)) := by
          intro z
          have hv_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
              (1 / N : ℝ) • v_fun k p.1) :=
            ((hv_cont k).comp continuous_fst).const_smul (1 / N : ℝ)
          exact h_cont.comp (((continuous_fst.add continuous_const).add hv_c).prodMk
            (continuous_snd.add hv_c))
        let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d) → ℝ := fun p z =>
          evalBranch N v_fun ψ lam m (k + 1)
            (p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1)
            (p.2 + (1 / N : ℝ) • v_fun k p.1)
        let bnd : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
          C * (1 / Real.sqrt N) * ‖z‖ +
            C * (1 + (‖p0.1‖ + 1) + (‖p0.2‖ + 1) + 2 * (1 / (N : ℝ)) * C_v)
        have h_int_bnd : Integrable bnd (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
          (hint_n.const_mul (C * (1 / Real.sqrt N))).add
            (integrable_const (C * (1 + (‖p0.1‖ + 1) + (‖p0.2‖ + 1) + 2 * (1 / (N : ℝ)) * C_v)))
        refine continuousAt_of_dominated (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
          (F := F) (x₀ := p0) (bound := bnd)
          (Filter.Eventually.of_forall fun p => (h_cont_p p).aestronglyMeasurable)
          ?_ h_int_bnd ?_
        · refine Filter.Eventually.mono (Metric.ball_mem_nhds p0 zero_lt_one) fun p hp => ae_of_all _ fun z => ?_
          rw [dist_eq_norm] at hp
          have hp1 : ‖p.1‖ ≤ ‖p0.1‖ + 1 := by
            have := norm_le_norm_add_norm_sub' p.1 p0.1
            have : ‖p.1 - p0.1‖ ≤ ‖p - p0‖ := norm_fst_le (p - p0)
            linarith
          have hp2 : ‖p.2‖ ≤ ‖p0.2‖ + 1 := by
            have := norm_le_norm_add_norm_sub' p.2 p0.2
            have : ‖p.2 - p0.2‖ ≤ ‖p - p0‖ := norm_snd_le (p - p0)
            linarith
          rw [Real.norm_eq_abs]
          have hn1 : ‖p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1‖ ≤
              ‖p.1‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v := by
            calc ‖p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1‖
                ≤ ‖p.1 + (1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k p.1‖ := norm_add_le _ _
              _ ≤ ‖p.1‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k p.1‖ := by
                  gcongr; exact norm_add_le _ _
              _ ≤ ‖p.1‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                    Real.norm_of_nonneg (by positivity)]
                  gcongr; exact hv_bd k p.1
          have hn2 : ‖p.2 + (1 / N : ℝ) • v_fun k p.1‖ ≤ ‖p.2‖ + (1 / (N : ℝ)) * C_v := by
            calc ‖p.2 + (1 / N : ℝ) • v_fun k p.1‖ ≤ ‖p.2‖ + ‖(1 / N : ℝ) • v_fun k p.1‖ :=
                  norm_add_le _ _
              _ ≤ ‖p.2‖ + (1 / (N : ℝ)) * C_v := by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                  gcongr; exact hv_bd k p.1
          calc |evalBranch N v_fun ψ lam m (k + 1) _ _|
              ≤ C * (1 + ‖p.1 + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k p.1‖ +
                  ‖p.2 + (1 / N : ℝ) • v_fun k p.1‖) := h_bd _ _
            _ ≤ C * (1 + (‖p0.1‖ + 1 + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v) +
                  (‖p0.2‖ + 1 + (1 / (N : ℝ)) * C_v)) := by
                gcongr <;> linarith
            _ = C * (1 / Real.sqrt N) * ‖z‖ +
                  C * (1 + (‖p0.1‖ + 1) + (‖p0.2‖ + 1) + 2 * (1 / (N : ℝ)) * C_v) := by ring
        · filter_upwards with z
          exact (h_cont_z z).continuousAt
      have h_quad_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (lam / (2 * N : ℝ)) * ‖v_fun k p.1‖ ^ 2) :=
        continuous_const.mul ((((hv_cont k).comp continuous_fst).norm).pow 2)
      have h_nint_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _) :=
        integral_nonneg fun _ => norm_nonneg _
      refine ⟨h_cont_int.sub h_quad_c,
        C * (1 + (1 / Real.sqrt N) * (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)) +
          2 * (1 / (N : ℝ)) * C_v) + |lam / (2 * N : ℝ)| * C_v ^ 2, by positivity, fun x s => ?_⟩
      have h_int_bd : |∫ z : EuclideanSpace ℝ (Fin d), evalBranch N v_fun ψ lam m (k + 1)
          (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
          (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)| ≤
          C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v +
            (1 / Real.sqrt N) * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)) := by
        calc |∫ z, evalBranch N v_fun ψ lam m (k + 1)
              (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
              (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)|
            ≤ ∫ z, |evalBranch N v_fun ψ lam m (k + 1)
                (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
                (s + (1 / N : ℝ) • v_fun k x)| ∂(stdGaussian _) := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (fun z => evalBranch N v_fun ψ lam m (k + 1)
                    (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
                    (s + (1 / N : ℝ) • v_fun k x))
          _ ≤ ∫ z, (C * (1 / Real.sqrt N) * ‖z‖ +
                C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v)) ∂(stdGaussian _) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                ((hint_n.const_mul _).add (integrable_const _)) (ae_of_all _ fun z => ?_)
              have hn1 : ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖ ≤
                  ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v := by
                calc ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖
                    ≤ ‖x + (1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k x‖ := norm_add_le _ _
                  _ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k x‖ := by
                      gcongr; exact norm_add_le _ _
                  _ ≤ ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v := by
                      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                        Real.norm_of_nonneg (by positivity)]
                      gcongr; exact hv_bd k x
              have hn2 : ‖s + (1 / N : ℝ) • v_fun k x‖ ≤ ‖s‖ + (1 / (N : ℝ)) * C_v := by
                calc ‖s + (1 / N : ℝ) • v_fun k x‖ ≤ ‖s‖ + ‖(1 / N : ℝ) • v_fun k x‖ :=
                      norm_add_le _ _
                  _ ≤ ‖s‖ + (1 / (N : ℝ)) * C_v := by
                      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                      gcongr; exact hv_bd k x
              calc |evalBranch N v_fun ψ lam m (k + 1) _ _|
                  ≤ C * (1 + ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖ +
                      ‖s + (1 / N : ℝ) • v_fun k x‖) := h_bd _ _
                _ ≤ C * (1 + (‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v) +
                      (‖s‖ + (1 / (N : ℝ)) * C_v)) := by gcongr
                _ = C * (1 / Real.sqrt N) * ‖z‖ +
                      C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v) := by ring
          _ = C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v +
                (1 / Real.sqrt N) * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)) := by
              rw [integral_add (hint_n.const_mul _) (integrable_const _), integral_const_mul,
                integral_const]
              simp; ring
      dsimp only [evalBranch]
      have h_quad : |(lam / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2| ≤ |lam / (2 * N : ℝ)| * C_v ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v_fun k x‖)]
        gcongr; exact hv_bd k x
      have h1xs : 1 ≤ 1 + ‖x‖ + ‖s‖ := by linarith [norm_nonneg x, norm_nonneg s]
      have hint_n_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _) :=
        integral_nonneg fun _ => norm_nonneg _
      calc |∫ z, evalBranch N v_fun ψ lam m (k + 1) _ _ ∂(stdGaussian _) -
            (lam / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2|
          ≤ |∫ z, evalBranch N v_fun ψ lam m (k + 1) _ _ ∂(stdGaussian _)| +
              |(lam / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2| := abs_sub _ _
        _ ≤ C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v +
              (1 / Real.sqrt N) * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)) +
              |lam / (2 * N : ℝ)| * C_v ^ 2 := by gcongr
        _ ≤ _ := by
            have h_diff1 : 0 ≤ C * (‖x‖ + ‖s‖) * ((1 / Real.sqrt N) *
                (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)) +
                2 * (1 / (N : ℝ)) * C_v) := by positivity
            have h_diff2 : |lam / (2 * N : ℝ)| * C_v ^ 2 ≤
                (|lam / (2 * N : ℝ)| * C_v ^ 2) * (1 + ‖x‖ + ‖s‖) :=
              le_mul_of_one_le_right (by positivity) h1xs
            linarith

lemma evalBranch_integrable {d : ℕ} (N : ℕ)
    (v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_cont : ∀ k, Continuous (v_fun k))
    {C_v : ℝ} (hCv : 0 ≤ C_v) (hv_bd : ∀ k x, ‖v_fun k x‖ ≤ C_v)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψc : Continuous ψ)
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) (lam : ℝ) (m k : ℕ)
    (x s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      evalBranch N v_fun ψ lam m (k + 1)
        (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
        (s + (1 / N : ℝ) • v_fun k x)) (stdGaussian _) := by
  obtain ⟨h_cont, C, hC, h_bd⟩ := evalBranch_continuous_and_growth N v_fun hv_cont hCv hv_bd
    hψc hK hlip hlin lam m (k + 1)
  have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
  have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
      x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x) :=
    (((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z)).const_smul
      (1 / Real.sqrt N)).const_add x).add continuous_const
  refine ((hint_n.const_mul (C * (1 / Real.sqrt N))).add
    (integrable_const (C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v)))).mono'
    (h_cont.comp (hc1.prodMk continuous_const)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have hn1 : ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖ ≤
      ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v := by
    calc ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖
        ≤ ‖x + (1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k x‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
          gcongr; exact hv_bd k x
  have hn2 : ‖s + (1 / N : ℝ) • v_fun k x‖ ≤ ‖s‖ + (1 / (N : ℝ)) * C_v := by
    calc ‖s + (1 / N : ℝ) • v_fun k x‖ ≤ ‖s‖ + ‖(1 / N : ℝ) • v_fun k x‖ := norm_add_le _ _
      _ ≤ ‖s‖ + (1 / (N : ℝ)) * C_v := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr; exact hv_bd k x
  calc |evalBranch N v_fun ψ lam m (k + 1) _ _|
      ≤ C * (1 + ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖ +
          ‖s + (1 / N : ℝ) • v_fun k x‖) := h_bd _ _
    _ ≤ C * (1 + (‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_v) +
          (‖s‖ + (1 / (N : ℝ)) * C_v)) := by gcongr
    _ = C * (1 / Real.sqrt N) * ‖z‖ + C * (1 + ‖x‖ + ‖s‖ + 2 * (1 / (N : ℝ)) * C_v) := by ring

lemma evalBranch_le_uLam {d : ℕ} (N : ℕ) (hN : 0 < N)
    (v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_cont : ∀ k, Continuous (v_fun k))
    {C_v : ℝ} (hCv : 0 ≤ C_v) (hv_bd : ∀ k x, ‖v_fun k x‖ ≤ C_v)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψc : Continuous ψ)
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) {lam : ℝ} (hlam : 0 < lam) :
    ∀ m k : ℕ, m + k = N → ∀ x s : EuclideanSpace ℝ (Fin d),
      evalBranch N v_fun ψ lam m k x s ≤ uLam ψ lam (k / N : ℝ) (x + (lam - 1) • s) := by
  intro m
  induction m with
  | zero =>
      intro k hk x s
      have hk_eq : k = N := by omega
      rw [hk_eq]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      unfold evalBranch uLam vLam
      rw [div_self hN_pos.ne', sub_self, Real.sqrt_zero]
      simp only [zero_smul, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [Real.log_exp, one_div, inv_mul_cancel_left₀ hlam.ne']
  | succ m ih =>
      intro k hk x s
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hk1_le : k + 1 ≤ N := by omega
      set t0 : ℝ := (k : ℝ) / N
      set t1 : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ht01 : t0 ≤ t1 := by dsimp [t0, t1]; gcongr; exact Nat.le_succ k
      have ht1 : t1 ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk1_le)
      have ht_diff : Real.sqrt (t1 - t0) = 1 / Real.sqrt N := by
        dsimp [t0, t1]; push_cast
        rw [show ((k : ℝ) + 1) / N - (k : ℝ) / N = (1 : ℝ) / N by ring,
          Real.sqrt_div zero_le_one, Real.sqrt_one]
      let W : EuclideanSpace ℝ (Fin d) → ℝ := uLam ψ lam t1
      have hWc : Continuous W := continuous_of_lip hK (uLam_lipschitz hψc hK hlip hlin hlam t1)
      obtain ⟨C_W, hCW, hW_growth⟩ := uLam_linear_growth hψc hK hlip hlin hlam
      have hWlin : ∀ y, |W y| ≤ C_W * (1 + ‖y‖) :=
        hW_growth t1 ⟨by dsimp [t1]; positivity, ht1⟩
      have h_lhs_int := evalBranch_integrable N v_fun hv_cont hCv hv_bd hψc hK hlip hlin lam m k x s
      have h_rhs_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          W ((x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x))
          (stdGaussian _) := by
        have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
          simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
        refine ((hint_n.const_mul (C_W * (1 / Real.sqrt N))).add
          (integrable_const (C_W * (1 + ‖x + (lam - 1) • s‖ + (lam / N) * C_v)))).mono'
          (hWc.comp (continuous_add_smul_add (x + (lam - 1) • s) ((lam / N) • v_fun k x)
            (1 / Real.sqrt N))).aestronglyMeasurable ?_
        filter_upwards with z
        rw [Real.norm_eq_abs]
        have hn : ‖(x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x‖ ≤
            ‖x + (lam - 1) • s‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * C_v := by
          calc ‖(x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x‖
              ≤ ‖(x + (lam - 1) • s) + (1 / Real.sqrt N) • z‖ + ‖(lam / N) • v_fun k x‖ :=
                norm_add_le _ _
            _ ≤ ‖x + (lam - 1) • s‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(lam / N) • v_fun k x‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ ‖x + (lam - 1) • s‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * C_v := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                  Real.norm_of_nonneg (by positivity)]
                gcongr; exact hv_bd k x
        calc |W ((x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x)|
            ≤ C_W * (1 + ‖(x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x‖) :=
              hWlin _
          _ ≤ C_W * (1 + (‖x + (lam - 1) • s‖ + (1 / Real.sqrt N) * ‖z‖ + (lam / N) * C_v)) := by
              gcongr
          _ = C_W * (1 / Real.sqrt N) * ‖z‖ +
              C_W * (1 + ‖x + (lam - 1) • s‖ + (lam / N) * C_v) := by ring
      have h_step_mono : (∫ z : EuclideanSpace ℝ (Fin d),
            evalBranch N v_fun ψ lam m (k + 1)
              (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
              (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)) ≤
          ∫ z : EuclideanSpace ℝ (Fin d),
            W ((x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x)
            ∂(stdGaussian _) := by
        refine integral_mono h_lhs_int h_rhs_int fun z => ?_
        have harg : (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x) +
              (lam - 1) • (s + (1 / N : ℝ) • v_fun k x) =
            (x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x := by
          calc (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x) +
                (lam - 1) • (s + (1 / N : ℝ) • v_fun k x)
              = (x + (lam - 1) • s) + (1 / Real.sqrt N) • z +
                  ((1 / N : ℝ) • v_fun k x + (lam - 1) • ((1 / N : ℝ) • v_fun k x)) := by
                rw [smul_add]; abel
            _ = (x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x := by
                congr 1
                calc (1 / N : ℝ) • v_fun k x + (lam - 1) • ((1 / N : ℝ) • v_fun k x)
                    = (1 : ℝ) • ((1 / N : ℝ) • v_fun k x) +
                        (lam - 1) • ((1 / N : ℝ) • v_fun k x) := by rw [one_smul]
                  _ = (1 + (lam - 1)) • ((1 / N : ℝ) • v_fun k x) := (add_smul _ _ _).symm
                  _ = lam • ((1 / N : ℝ) • v_fun k x) := by ring_nf
                  _ = (lam / N) • v_fun k x := by rw [smul_smul]; ring_nf
        have hih := ih (k + 1) (by omega)
          (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
          (s + (1 / N : ℝ) • v_fun k x)
        simpa only [W, t1, harg] using hih
      have h_cm := one_step_cameron_martin_jensen hWc hCW hWlin hlam hN
        (x + (lam - 1) • s) (v_fun k x)
      have h_conv := uLam_conv_step hψc hK hlin hlam ht01 ht1 (x + (lam - 1) • s)
      dsimp only [evalBranch]
      calc (∫ z, evalBranch N v_fun ψ lam m (k + 1)
              (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
              (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)) -
            (lam / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2
          ≤ (∫ z, W ((x + (lam - 1) • s) + (1 / Real.sqrt N) • z + (lam / N) • v_fun k x)
              ∂(stdGaussian _)) - (lam / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2 := by linarith
        _ ≤ (1 / lam) * Real.log (∫ z, Real.exp (lam * W ((x + (lam - 1) • s) +
              (1 / Real.sqrt N) • z)) ∂(stdGaussian _)) := h_cm
        _ = uLam ψ lam t0 (x + (lam - 1) • s) := by
            rw [h_conv]; simp only [W, ht_diff]

lemma evalBranch_convex_combo {d : ℕ} (N : ℕ)
    (v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv_cont : ∀ k, Continuous (v_fun k))
    {C_v : ℝ} (hCv : 0 ≤ C_v) (hv_bd : ∀ k x, ‖v_fun k x‖ ≤ C_v)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |ψ x - ψ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖)) {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∀ m k : ℕ, ∀ x s : EuclideanSpace ℝ (Fin d),
      2 * evalBranch N v_fun ψ 1 m k x s ≤
        evalBranch N v_fun ψ (1 + ε) m k x s + evalBranch N v_fun ψ (1 - ε) m k x s := by
  intro m
  induction m with
  | zero =>
      intro k x s
      unfold evalBranch
      simp only [sub_self, zero_smul, add_zero, add_sub_cancel_left]
      have hsub : 1 - ε - 1 = -ε := by ring
      rw [hsub]
      have hconv := hψ_conv.2 (Set.mem_univ (x + ε • s)) (Set.mem_univ (x + (-ε) • s))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) • (x + ε • s) + (1 / 2 : ℝ) • (x + (-ε) • s) = x := by
        rw [smul_add, smul_add, smul_smul, smul_smul]
        calc (1 / 2 : ℝ) • x + (1 / 2 * ε) • s + ((1 / 2 : ℝ) • x + (1 / 2 * -ε) • s)
            = ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x) + ((1 / 2 * ε) • s + (1 / 2 * -ε) • s) := by
              abel
          _ = (1 / 2 + 1 / 2 : ℝ) • x + (1 / 2 * ε + 1 / 2 * -ε) • s := by
              rw [← add_smul, ← add_smul]
          _ = x := by norm_num
      rw [hmid] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
  | succ m ih =>
      intro k x s
      have hint1 := evalBranch_integrable N v_fun hv_cont hCv hv_bd hψc hK hlip hlin 1 m k x s
      have hint_p := evalBranch_integrable N v_fun hv_cont hCv hv_bd hψc hK hlip hlin (1 + ε) m k x s
      have hint_m := evalBranch_integrable N v_fun hv_cont hCv hv_bd hψc hK hlip hlin (1 - ε) m k x s
      have h_int : 2 * ∫ z, evalBranch N v_fun ψ 1 m (k + 1)
            (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
            (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _) ≤
          (∫ z, evalBranch N v_fun ψ (1 + ε) m (k + 1)
            (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
            (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)) +
          (∫ z, evalBranch N v_fun ψ (1 - ε) m (k + 1)
            (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
            (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)) := by
        rw [← integral_const_mul 2, ← integral_add hint_p hint_m]
        refine integral_mono (hint1.const_mul 2) (hint_p.add hint_m) fun z => ?_
        exact ih (k + 1) _ _
      dsimp only [evalBranch]
      have h_quad : 2 * ((1 / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2) =
          ((1 + ε) / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2 + ((1 - ε) / (2 * N : ℝ)) * ‖v_fun k x‖ ^ 2 := by
        ring
      linarith

/-! #### Smooth derivatives of phiMoll and PDE for v(t, x) / u(t, x) at lam = 1 -/

noncomputable def D1ψ {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x h1 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConv φ δ (kerP1 δ h1) x

noncomputable def D2ψ {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConv φ δ (kerP2 δ h1 h2) x

noncomputable def D3ψ {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x h1 h2 h3 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConv φ δ (kerP3 δ h1 h2 h3) x

noncomputable def D4ψ {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x h1 h2 h3 h4 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussConv φ δ (kerP4 δ h1 h2 h3 h4) x

noncomputable def gradψ {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, D1ψ φ δ x (EuclideanSpace.basisFun (Fin d) ℝ i) •
    EuclideanSpace.basisFun (Fin d) ℝ i

lemma hasDerivAt_phiMoll {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => phiMoll φ δ (x + s • h)) (D1ψ φ δ (x + r • h) h) r := by
  have heq : (fun s : ℝ => phiMoll φ δ (x + s • h)) =
      fun s => gaussConv φ δ (fun _ => 1) (x + s • h) := by
    ext s; exact phiMoll_eq_gaussConv hφm hδ (x + s • h)
  rw [heq]
  have hd := hasDerivAt_gaussConv hφm hlin hδ h (P := fun _ => (1 : ℝ)) (DP := fun _ => 0)
    (by fun_prop) (by fun_prop) (fun u => hasDerivAt_const 0 (1 : ℝ))
    (C := 1) (m := 0) (fun u => by norm_num) x r
  refine hd.congr_deriv ?_
  dsimp only [D1ψ, gaussConv, kerP1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

lemma hasDerivAt_D1ψ {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => D1ψ φ δ (x + s • h2) h1) (D2ψ φ δ (x + r • h2) h1 h2) r := by
  have hC : ∀ u, |kerP1 δ h1 u| ≤ ((1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖)) * (1 + ‖u‖) ^ 1 ∧
      |-(⟪h1, h2⟫ / δ ^ 2)| ≤ ((1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖)) * (1 + ‖u‖) ^ 1 := by
    intro u
    have h12n : 1 ≤ 1 + ‖h2‖ := le_add_of_nonneg_right (norm_nonneg h2)
    have h12s : ‖h2‖ ≤ 1 + ‖h2‖ := le_add_of_nonneg_left zero_le_one
    have h1u : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
    refine ⟨?_, ?_⟩
    · refine (kerP1_bound hδ h1 u).trans ?_
      rw [pow_one]
      calc (1 / δ ^ 2) * ‖h1‖ * (1 + ‖u‖) = (1 / δ ^ 2) * ‖h1‖ * 1 * (1 + ‖u‖) := by ring
        _ ≤ (1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖) * (1 + ‖u‖) := by gcongr
    · rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
      have hcs := abs_real_inner_le_norm h1 h2
      calc |⟪h1, h2⟫| / δ ^ 2 ≤ (‖h1‖ * ‖h2‖) / δ ^ 2 := by gcongr
        _ = (1 / δ ^ 2) * ‖h1‖ * ‖h2‖ * 1 := by ring
        _ ≤ (1 / δ ^ 2) * ‖h1‖ * (1 + ‖h2‖) * (1 + ‖u‖) ^ 1 := by rw [pow_one]; gcongr
  have hd := hasDerivAt_gaussConv hφm hlin hδ h2 (P := kerP1 δ h1)
    (DP := fun _ => -(⟪h1, h2⟫ / δ ^ 2)) (by unfold kerP1; fun_prop) (by fun_prop)
    (kerP1_hasDerivAt δ h1 h2) hC x r
  refine hd.congr_deriv ?_
  dsimp only [D2ψ, gaussConv, kerP1, kerP2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

lemma hasDerivAt_D2ψ {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h2 h3 : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => D2ψ φ δ (x + s • h3) h1 h2) (D3ψ φ δ (x + r • h3) h1 h2 h3) r := by
  let C2 := (1 / δ ^ 2 + 1 / δ ^ 4 + 2 / δ ^ 4) * (‖h1‖ * ‖h2‖ * (1 + ‖h3‖))
  have hbd2 : ∀ u : EuclideanSpace ℝ (Fin d),
      |kerP2 δ h1 h2 u| ≤ C2 * (1 + ‖u‖) ^ 2 ∧
      |-(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫) / δ ^ 4| ≤ C2 * (1 + ‖u‖) ^ 2 := by
    intro u
    have h1u : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg u)
    have h3n : 1 ≤ 1 + ‖h3‖ := le_add_of_nonneg_right (norm_nonneg h3)
    have h3s : ‖h3‖ ≤ 1 + ‖h3‖ := le_add_of_nonneg_left zero_le_one
    have hu1 : ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
    refine ⟨?_, ?_⟩
    · refine (kerP2_bound hδ h1 h2 u).trans ?_
      have hc : 1 / δ ^ 2 + 1 / δ ^ 4 ≤ 1 / δ ^ 2 + 1 / δ ^ 4 + 2 / δ ^ 4 :=
        le_add_of_nonneg_right (by positivity)
      calc (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖) * (1 + ‖u‖) ^ 2
          = (1 / δ ^ 2 + 1 / δ ^ 4) * (‖h1‖ * ‖h2‖ * 1) * (1 + ‖u‖) ^ 2 := by ring
        _ ≤ C2 * (1 + ‖u‖) ^ 2 := by dsimp only [C2]; gcongr
    · rw [abs_div, abs_of_pos (pow_pos hδ 4), abs_neg]
      have t1 := abs_add_le (⟪h3, h1⟫ * ⟪u, h2⟫) (⟪u, h1⟫ * ⟪h3, h2⟫)
      have h31 := abs_real_inner_le_norm h3 h1
      have hu2 := abs_real_inner_le_norm u h2
      have hu1' := abs_real_inner_le_norm u h1
      have h32 := abs_real_inner_le_norm h3 h2
      rw [abs_mul, abs_mul] at t1
      have hc : 2 / δ ^ 4 ≤ 1 / δ ^ 2 + 1 / δ ^ 4 + 2 / δ ^ 4 :=
        le_add_of_nonneg_left (by positivity)
      calc |⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫| / δ ^ 4
          ≤ (|⟪h3, h1⟫| * |⟪u, h2⟫| + |⟪u, h1⟫| * |⟪h3, h2⟫|) / δ ^ 4 := by gcongr
        _ ≤ (‖h3‖ * ‖h1‖ * (‖u‖ * ‖h2‖) + ‖u‖ * ‖h1‖ * (‖h3‖ * ‖h2‖)) / δ ^ 4 := by
            gcongr
        _ = (2 / δ ^ 4) * (‖h1‖ * ‖h2‖ * ‖h3‖) * ‖u‖ := by ring
        _ ≤ C2 * (1 + ‖u‖) ^ 2 := by dsimp only [C2]; gcongr
  have hd := hasDerivAt_gaussConv hφm hlin hδ h3 (P := kerP2 δ h1 h2)
    (DP := fun u => -(⟪h3, h1⟫ * ⟪u, h2⟫ + ⟪u, h1⟫ * ⟪h3, h2⟫) / δ ^ 4)
    (by unfold kerP2; fun_prop) (by fun_prop) (kerP2_hasDerivAt δ h1 h2 h3) hbd2 x r
  refine hd.congr_deriv ?_
  dsimp only [D3ψ, gaussConv, kerP2, kerP3]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

lemma hasDerivAt_D3ψ {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h2 h3 h4 : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    HasDerivAt (fun s : ℝ => D3ψ φ δ (x + s • h4) h1 h2 h3) (D4ψ φ δ (x + r • h4) h1 h2 h3 h4) r := by
  let C3 := (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * (1 + ‖h4‖))
  have hbd3 : ∀ u : EuclideanSpace ℝ (Fin d),
      |kerP3 δ h1 h2 h3 u| ≤ C3 * (1 + ‖u‖) ^ 3 ∧
      |kerDP3 δ h1 h2 h3 h4 u| ≤ C3 * (1 + ‖u‖) ^ 3 := by
    intro u
    have h4s : ‖h4‖ ≤ 1 + ‖h4‖ := le_add_of_nonneg_left zero_le_one
    have h4n : 1 ≤ 1 + ‖h4‖ := le_add_of_nonneg_right (norm_nonneg h4)
    refine ⟨?_, ?_⟩
    · refine (kerP3_bound hδ h1 h2 h3 u).trans ?_
      have hc : 3 / δ ^ 4 + 1 / δ ^ 6 ≤ 3 / δ ^ 4 + 3 / δ ^ 6 := by gcongr; norm_num
      dsimp only [C3]
      calc (3 / δ ^ 4 + 1 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖) * (1 + ‖u‖) ^ 3
          = (3 / δ ^ 4 + 1 / δ ^ 6) * ((‖h1‖ * ‖h2‖ * ‖h3‖) * 1) * (1 + ‖u‖) ^ 3 := by ring
        _ ≤ (3 / δ ^ 4 + 3 / δ ^ 6) * (‖h1‖ * ‖h2‖ * ‖h3‖ * (1 + ‖h4‖)) * (1 + ‖u‖) ^ 3 := by
            have : 0 ≤ ‖h1‖ * ‖h2‖ * ‖h3‖ := by positivity
            gcongr
    · refine (kerDP3_bound hδ h1 h2 h3 h4 u).trans ?_
      dsimp only [C3]; gcongr
  exact hasDerivAt_gaussConv hφm hlin hδ h4 (P := kerP3 δ h1 h2 h3)
    (DP := kerDP3 δ h1 h2 h3 h4) (by unfold kerP3; fun_prop) (by unfold kerDP3; fun_prop)
    (kerP3_hasDerivAt δ h1 h2 h3 h4) hbd3 x r

lemma gaussConv_linear_ker {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    {P1 P2 : EuclideanSpace ℝ (Fin d) → ℝ} (hP1m : Measurable P1) (hP2m : Measurable P2)
    {C1 C2 : ℝ} {m1 m2 : ℕ} (hP1 : ∀ u, |P1 u| ≤ C1 * (1 + ‖u‖) ^ m1)
    (hP2 : ∀ u, |P2 u| ≤ C2 * (1 + ‖u‖) ^ m2) (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussConv φ δ (fun u => a * P1 u + b * P2 u) x =
      a * gaussConv φ δ P1 x + b * gaussConv φ δ P2 x := by
  have hint1 := integrable_gaussConv hφm hlin hδ hP1m hP1 x
  have hint2 := integrable_gaussConv hφm hlin hδ hP2m hP2 x
  unfold gaussConv
  rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

lemma D1ψ_add {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) :
    D1ψ φ δ x (h1 + h2) = D1ψ φ δ x h1 + D1ψ φ δ x h2 := by
  unfold D1ψ
  have heq : kerP1 δ (h1 + h2) = fun u => 1 * kerP1 δ h1 u + 1 * kerP1 δ h2 u := by
    ext u; simp only [kerP1, inner_add_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP1; fun_prop) (by unfold kerP1; fun_prop)
    (m1 := 1) (m2 := 1) (fun u => by simpa only [pow_one] using kerP1_bound hδ h1 u)
    (fun u => by simpa only [pow_one] using kerP1_bound hδ h2 u)]
  ring

lemma D1ψ_smul {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (h1 : EuclideanSpace ℝ (Fin d)) :
    D1ψ φ δ x (c • h1) = c * D1ψ φ δ x h1 := by
  unfold D1ψ
  have heq : kerP1 δ (c • h1) = fun u => c * kerP1 δ h1 u + 0 * kerP1 δ h1 u := by
    ext u; simp only [kerP1, real_inner_smul_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP1; fun_prop) (by unfold kerP1; fun_prop)
    (m1 := 1) (m2 := 1) (fun u => by simpa only [pow_one] using kerP1_bound hδ h1 u)
    (fun u => by simpa only [pow_one] using kerP1_bound hδ h1 u)]
  ring

lemma D2ψ_add_left {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h1' h2 : EuclideanSpace ℝ (Fin d)) :
    D2ψ φ δ x (h1 + h1') h2 = D2ψ φ δ x h1 h2 + D2ψ φ δ x h1' h2 := by
  unfold D2ψ
  have heq : kerP2 δ (h1 + h1') h2 = fun u => 1 * kerP2 δ h1 h2 u + 1 * kerP2 δ h1' h2 u := by
    ext u; simp only [kerP2, inner_add_left, inner_add_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP2; fun_prop) (by unfold kerP2; fun_prop)
    (kerP2_bound hδ h1 h2) (kerP2_bound hδ h1' h2)]
  ring

lemma D2ψ_smul_left {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (h1 h2 : EuclideanSpace ℝ (Fin d)) :
    D2ψ φ δ x (c • h1) h2 = c * D2ψ φ δ x h1 h2 := by
  unfold D2ψ
  have heq : kerP2 δ (c • h1) h2 = fun u => c * kerP2 δ h1 h2 u + 0 * kerP2 δ h1 h2 u := by
    ext u; simp only [kerP2, real_inner_smul_left, real_inner_smul_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP2; fun_prop) (by unfold kerP2; fun_prop)
    (kerP2_bound hδ h1 h2) (kerP2_bound hδ h1 h2)]
  ring

lemma D2ψ_comm {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) :
    D2ψ φ δ x h1 h2 = D2ψ φ δ x h2 h1 := by
  unfold D2ψ gaussConv kerP2
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [real_inner_comm h1 h2]
  ring

lemma D3ψ_add_left {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h1' h2 h3 : EuclideanSpace ℝ (Fin d)) :
    D3ψ φ δ x (h1 + h1') h2 h3 = D3ψ φ δ x h1 h2 h3 + D3ψ φ δ x h1' h2 h3 := by
  unfold D3ψ
  have heq : kerP3 δ (h1 + h1') h2 h3 = fun u => 1 * kerP3 δ h1 h2 h3 u + 1 * kerP3 δ h1' h2 h3 u := by
    ext u; simp only [kerP3, inner_add_left, inner_add_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP3; fun_prop) (by unfold kerP3; fun_prop)
    (kerP3_bound hδ h1 h2 h3) (kerP3_bound hδ h1' h2 h3)]
  ring

lemma D3ψ_smul_left {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (h1 h2 h3 : EuclideanSpace ℝ (Fin d)) :
    D3ψ φ δ x (c • h1) h2 h3 = c * D3ψ φ δ x h1 h2 h3 := by
  unfold D3ψ
  have heq : kerP3 δ (c • h1) h2 h3 = fun u => c * kerP3 δ h1 h2 h3 u + 0 * kerP3 δ h1 h2 h3 u := by
    ext u; simp only [kerP3, real_inner_smul_left, real_inner_smul_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP3; fun_prop) (by unfold kerP3; fun_prop)
    (kerP3_bound hδ h1 h2 h3) (kerP3_bound hδ h1 h2 h3)]
  ring

lemma D3ψ_add_right {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h2 h3 h3' : EuclideanSpace ℝ (Fin d)) :
    D3ψ φ δ x h1 h2 (h3 + h3') = D3ψ φ δ x h1 h2 h3 + D3ψ φ δ x h1 h2 h3' := by
  unfold D3ψ
  have heq : kerP3 δ h1 h2 (h3 + h3') = fun u => 1 * kerP3 δ h1 h2 h3 u + 1 * kerP3 δ h1 h2 h3' u := by
    ext u; simp only [kerP3, inner_add_left, inner_add_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP3; fun_prop) (by unfold kerP3; fun_prop)
    (kerP3_bound hδ h1 h2 h3) (kerP3_bound hδ h1 h2 h3')]
  ring

lemma D3ψ_smul_right {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) (c : ℝ) (h3 : EuclideanSpace ℝ (Fin d)) :
    D3ψ φ δ x h1 h2 (c • h3) = c * D3ψ φ δ x h1 h2 h3 := by
  unfold D3ψ
  have heq : kerP3 δ h1 h2 (c • h3) = fun u => c * kerP3 δ h1 h2 h3 u + 0 * kerP3 δ h1 h2 h3 u := by
    ext u; simp only [kerP3, real_inner_smul_left, real_inner_smul_right]; ring
  rw [heq, gaussConv_linear_ker hφm hlin hδ (by unfold kerP3; fun_prop) (by unfold kerP3; fun_prop)
    (kerP3_bound hδ h1 h2 h3) (kerP3_bound hδ h1 h2 h3)]
  ring

lemma sum_basisFun_eq {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, h.ofLp i • EuclideanSpace.basisFun (Fin d) ℝ i = h := by
  ext j
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

lemma D1ψ_sum_basis {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    D1ψ φ δ x h = ∑ i : Fin d, h.ofLp i * D1ψ φ δ x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  conv_lhs => rw [← sum_basisFun_eq h]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simpa using D1ψ_smul hφm hlin hδ x 0 0
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, D1ψ_add hφm hlin hδ,
        D1ψ_smul hφm hlin hδ, ih]

lemma inner_gradψ {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    ⟪gradψ φ δ x, h⟫ = D1ψ φ δ x h := by
  rw [D1ψ_sum_basis hφm hlin hδ x h]
  unfold gradψ
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← sum_basisFun_eq h]
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

lemma gaussConv_continuous {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖)) {δ : ℝ} (hδ : 0 < δ)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hPm : Measurable P)
    {C : ℝ} {m : ℕ} (hP : ∀ u, |P u| ≤ C * (1 + ‖u‖) ^ m) :
    Continuous (gaussConv φ δ P) := by
  obtain ⟨L, hL, hLlip⟩ := gaussConv_lipschitz hφm hK hlip hlin hδ hPm hP
  exact continuous_of_lip hL hLlip

lemma hasDerivAt_x_stdGaussian {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ)
    {H DH : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHc : Continuous H) (hDHc : Continuous DH)
    {C_H C_DH : ℝ} (hCH : 0 ≤ C_H) (hCDH : 0 ≤ C_DH)
    (hH_bd : ∀ y, |H y| ≤ C_H) (hDH_bd : ∀ y, |DH y| ≤ C_DH)
    (h : EuclideanSpace ℝ (Fin d))
    (hH_deriv : ∀ y, HasDerivAt (fun s : ℝ => H (y + s • h)) (DH y) 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ w : EuclideanSpace ℝ (Fin d),
        H (x + r • h + Real.sqrt (1 - t) • w) *
          Real.exp (phiMoll φ δ (x + r • h + Real.sqrt (1 - t) • w))
        ∂(stdGaussian _))
      (∫ w : EuclideanSpace ℝ (Fin d),
        (DH (x + s • h + Real.sqrt (1 - t) • w) +
          H (x + s • h + Real.sqrt (1 - t) • w) *
            D1ψ φ δ (x + s • h + Real.sqrt (1 - t) • w) h) *
          Real.exp (phiMoll φ δ (x + s • h + Real.sqrt (1 - t) • w))
        ∂(stdGaussian _)) s := by
  set ψ := phiMoll φ δ
  have hψlip : ∀ a b, |ψ a - ψ b| ≤ K * ‖a - b‖ := by
    intro a b
    have hlin : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
      intro z
      have h1 := hlip z 0
      rw [sub_zero] at h1
      have h2 := abs_sub_abs_le_abs_sub (φ z) (φ 0)
      nlinarith [norm_nonneg z, abs_nonneg (φ 0)]
    exact phiMoll_lipschitz hK hlip hlin hφc δ a b
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨M1, _, _, _, hM1_nn, _, _, _, hM1, _, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : Continuous (fun y => D1ψ φ δ y h) :=
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ h)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r w =>
    H (x + r • h + Real.sqrt (1 - t) • w) *
      Real.exp (ψ (x + r • h + Real.sqrt (1 - t) • w))
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r w =>
    (DH (x + r • h + Real.sqrt (1 - t) • w) +
      H (x + r • h + Real.sqrt (1 - t) • w) *
        D1ψ φ δ (x + r • h + Real.sqrt (1 - t) • w) h) *
      Real.exp (ψ (x + r • h + Real.sqrt (1 - t) • w))
  let A_b : ℝ := K * Real.sqrt (1 - t)
  let C_b : ℝ := (C_DH + C_H * M1 * ‖h‖) * Real.exp (|ψ 0| + K * (‖x‖ + (|s| + 1) * ‖h‖))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun w => C_b * Real.exp (A_b * ‖w‖)
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (stdGaussian _) :=
    Filter.Eventually.of_forall fun r =>
      ((hHc.comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable
  have hF_int : Integrable (F s) (stdGaussian _) := by
    refine ((integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) (x + s • h)).const_mul C_H).mono'
      ((hHc.comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_mul_of_nonneg_right (hH_bd _) (Real.exp_pos _).le
  have hF'_meas : AEStronglyMeasurable (F' s) (stdGaussian _) :=
    (((hDHc.comp (continuous_add_smul _ _)).add
      ((hHc.comp (continuous_add_smul _ _)).mul
        (hD1c.comp (continuous_add_smul _ _)))).mul
      (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable
  have h_bound_int : Integrable bound (stdGaussian _) :=
    (integrable_exp_mul_norm_stdGaussian d A_b).const_mul C_b
  have h_bound : ∀ w : EuclideanSpace ℝ (Fin d), ∀ r ∈ Metric.ball s 1, ‖F' r w‖ ≤ bound w := by
    intro w r hr
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hr
    have hr_abs : |r| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub r s]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h_pre : |DH (x + r • h + Real.sqrt (1 - t) • w) +
        H (x + r • h + Real.sqrt (1 - t) • w) *
          D1ψ φ δ (x + r • h + Real.sqrt (1 - t) • w) h| ≤ C_DH + C_H * M1 * ‖h‖ := by
      calc |DH _ + H _ * D1ψ φ δ _ h|
          ≤ |DH _| + |H _| * |D1ψ φ δ _ h| := by
            simpa only [abs_mul] using (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ C_DH + C_H * (M1 * ‖h‖) := by gcongr; exact hDH_bd _; exact hH_bd _; exact hM1 _ h
        _ = C_DH + C_H * M1 * ‖h‖ := by ring
    have h_exp : Real.exp (ψ (x + r • h + Real.sqrt (1 - t) • w)) ≤
        Real.exp (|ψ 0| + K * (‖x‖ + (|s| + 1) * ‖h‖)) * Real.exp (A_b * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hψlip (x + r • h + Real.sqrt (1 - t) • w) 0)).2
      rw [sub_zero] at h1
      have h2 : ψ 0 ≤ |ψ 0| := le_abs_self _
      have hn : ‖x + r • h + Real.sqrt (1 - t) • w‖ ≤
          ‖x‖ + (|s| + 1) * ‖h‖ + Real.sqrt (1 - t) * ‖w‖ := by
        calc ‖x + r • h + Real.sqrt (1 - t) • w‖
            ≤ ‖x + r • h‖ + ‖Real.sqrt (1 - t) • w‖ := norm_add_le _ _
          _ ≤ ‖x‖ + ‖r • h‖ + ‖Real.sqrt (1 - t) • w‖ := by gcongr; exact norm_add_le _ _
          _ = ‖x‖ + |r| * ‖h‖ + Real.sqrt (1 - t) * ‖w‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ ‖x‖ + (|s| + 1) * ‖h‖ + Real.sqrt (1 - t) * ‖w‖ := by gcongr
      nlinarith
    calc |DH _ + H _ * D1ψ φ δ _ h| * Real.exp (ψ _)
        ≤ (C_DH + C_H * M1 * ‖h‖) *
            (Real.exp (|ψ 0| + K * (‖x‖ + (|s| + 1) * ‖h‖)) * Real.exp (A_b * ‖w‖)) :=
          mul_le_mul h_pre h_exp (Real.exp_pos _).le (by positivity)
      _ = bound w := by dsimp [bound, C_b]; ring
  have h_diff : ∀ w : EuclideanSpace ℝ (Fin d), ∀ r ∈ Metric.ball s 1,
      HasDerivAt (fun r' => F r' w) (F' r w) r := by
    intro w r _
    set y := x + r • h + Real.sqrt (1 - t) • w
    have hH_at : HasDerivAt (fun r' => H (x + r' • h + Real.sqrt (1 - t) • w)) (DH y) r := by
      have h1 := (hH_deriv y).comp_of_eq r ((hasDerivAt_id r).sub_const r) (sub_self r).symm
      rw [mul_one] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r' => ?_)
      dsimp only [Function.comp_def, y]
      congr 1; simp only [id_eq, sub_smul]; abel
    have hψ_at : HasDerivAt (fun r' => ψ (x + r' • h + Real.sqrt (1 - t) • w)) (D1ψ φ δ y h) r := by
      have h1 := hasDerivAt_phiMoll hφc.measurable hlin_φ hδ (x + Real.sqrt (1 - t) • w) h r
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r' => ?_)).congr_deriv ?_
      · dsimp only [ψ]; congr 1; abel
      · dsimp only [y]; congr 1; abel
    exact (hH_at.mul hψ_at.exp).congr_deriv (by dsimp only [F', y]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one)
    hF_meas hF_int hF'_meas (ae_of_all _ h_bound) h_bound_int (ae_of_all _ h_diff)).2

lemma hasDerivAt_t_stdGaussian {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ)
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {DG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D2G : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hGc : Continuous G)
    (hDGc : ∀ i : Fin d, Continuous (fun y => DG y (EuclideanSpace.basisFun (Fin d) ℝ i)))
    (hD2Gc : ∀ i : Fin d, Continuous (fun y => D2G y i))
    (hDG_sum : ∀ y h, DG y h = ∑ i : Fin d, h.ofLp i * DG y (EuclideanSpace.basisFun (Fin d) ℝ i))
    (hG_deriv : ∀ y h, HasDerivAt (fun s : ℝ => G (y + s • h)) (DG y h) 0)
    (hDG_deriv : ∀ i : Fin d, ∀ y,
      HasDerivAt (fun s : ℝ => DG (y + s • EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i)) (D2G y i) 0)
    {C_G : ℝ} (hCG : 0 ≤ C_G)
    (hG_bd : ∀ y, |G y| ≤ C_G)
    (hDG_bd : ∀ i : Fin d, ∀ y, |DG y (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤ C_G)
    (hD2G_bd : ∀ i : Fin d, ∀ y, |D2G y i| ≤ C_G)
    {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => ∫ w : EuclideanSpace ℝ (Fin d),
        G (x + Real.sqrt (1 - r) • w) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - r) • w))
        ∂(stdGaussian _))
      (-(1 / 2 : ℝ) * ∑ i : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
        (D2G (x + Real.sqrt (1 - t) • w) i +
          2 * DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) *
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          G (x + Real.sqrt (1 - t) • w) *
            (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
              (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
              (D1ψ φ δ (x + Real.sqrt (1 - t) • w)
                (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2)) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))
        ∂(stdGaussian _)) t := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip : ∀ a b, |ψ a - ψ b| ≤ K * ‖a - b‖ := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨M1, M2, _, _, hM1_nn, hM2_nn, _, _, hM1, hM2, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : ∀ i : Fin d, Continuous (fun y => D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ _)
  have hD2c : ∀ i : Fin d, Continuous (fun y => D2ψ φ δ y
      (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ _ _)
  set r0 : ℝ := (1 - t) / 2
  have hr0 : 0 < r0 := by dsimp [r0]; linarith
  set s_max : ℝ := Real.sqrt (3 / 2 * (1 - t))
  have hs_max_nn : 0 ≤ s_max := Real.sqrt_nonneg _
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r w =>
    G (x + Real.sqrt (1 - r) • w) * Real.exp (ψ (x + Real.sqrt (1 - r) • w))
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r w =>
    (-(1 / (2 * Real.sqrt (1 - r)))) *
      (DG (x + Real.sqrt (1 - r) • w) w +
        G (x + Real.sqrt (1 - r) • w) *
          D1ψ φ δ (x + Real.sqrt (1 - r) • w) w) *
      Real.exp (ψ (x + Real.sqrt (1 - r) • w))
  let C_b : ℝ := (1 / (2 * Real.sqrt r0)) * ((d : ℝ) * C_G + C_G * M1) *
    Real.exp (|ψ 0| + K * ‖x‖)
  let A_b : ℝ := K * s_max
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun w => C_b * ‖w‖ * Real.exp (A_b * ‖w‖)
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) (stdGaussian _) :=
    Filter.Eventually.of_forall fun r =>
      ((hGc.comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable
  have hF_int : Integrable (F t) (stdGaussian _) := by
    refine ((integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) x).const_mul C_G).mono'
      ((hGc.comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_mul_of_nonneg_right (hG_bd _) (Real.exp_pos _).le
  have hDG_cont : ∀ r : ℝ, Continuous (fun w : EuclideanSpace ℝ (Fin d) =>
      DG (x + Real.sqrt (1 - r) • w) w) := by
    intro r
    have heq : (fun w : EuclideanSpace ℝ (Fin d) => DG (x + Real.sqrt (1 - r) • w) w) =
        fun w => ∑ i : Fin d, w.ofLp i *
          DG (x + Real.sqrt (1 - r) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) := by
      ext w; exact hDG_sum _ w
    rw [heq]
    refine continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((hDGc i).comp (continuous_add_smul _ _))
  have hD1_cont : ∀ r : ℝ, Continuous (fun w : EuclideanSpace ℝ (Fin d) =>
      D1ψ φ δ (x + Real.sqrt (1 - r) • w) w) := by
    intro r
    have heq : (fun w : EuclideanSpace ℝ (Fin d) => D1ψ φ δ (x + Real.sqrt (1 - r) • w) w) =
        fun w => ∑ i : Fin d, w.ofLp i *
          D1ψ φ δ (x + Real.sqrt (1 - r) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) := by
      ext w; exact D1ψ_sum_basis hφc.measurable hlin_φ hδ _ w
    rw [heq]
    refine continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((hD1c i).comp (continuous_add_smul _ _))
  have hF'_meas : AEStronglyMeasurable (F' t) (stdGaussian _) :=
    ((((hDG_cont t).add ((hGc.comp (continuous_add_smul _ _)).mul
      (hD1_cont t))).const_mul _).mul
      (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable
  have h_bound_int : Integrable bound (stdGaussian _) := by
    simpa [bound, pow_one, mul_assoc] using
      (integrable_norm_pow_mul_exp_stdGaussian d 1 A_b).const_mul C_b
  have h_ball : ∀ r ∈ Metric.ball t r0, r0 < 1 - r ∧ 1 - r ≤ 3 / 2 * (1 - t) := by
    intro r hr
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_sub_lt_iff] at hr
    constructor <;> dsimp [r0] at * <;> linarith
  have h_bound : ∀ w : EuclideanSpace ℝ (Fin d), ∀ r ∈ Metric.ball t r0,
      ‖F' r w‖ ≤ bound w := by
    intro w r hr
    obtain ⟨hr_lo, hr_hi⟩ := h_ball r hr
    have hsqrt_lo : Real.sqrt r0 ≤ Real.sqrt (1 - r) := Real.sqrt_le_sqrt hr_lo.le
    have hsqrt_hi : Real.sqrt (1 - r) ≤ s_max := Real.sqrt_le_sqrt hr_hi
    have h_pre : |-(1 / (2 * Real.sqrt (1 - r)))| ≤ 1 / (2 * Real.sqrt r0) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      gcongr
    have h_DG_bd : |DG (x + Real.sqrt (1 - r) • w) w| ≤ (d : ℝ) * C_G * ‖w‖ := by
      rw [hDG_sum]
      calc |∑ i : Fin d, w.ofLp i * DG (x + Real.sqrt (1 - r) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)|
          ≤ ∑ i : Fin d, |w.ofLp i * DG (x + Real.sqrt (1 - r) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (‖w‖ * C_G) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
              (hDG_bd i _) (abs_nonneg _) (norm_nonneg w)
        _ = (d : ℝ) * C_G * ‖w‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h_GD1_bd : |G (x + Real.sqrt (1 - r) • w) * D1ψ φ δ (x + Real.sqrt (1 - r) • w) w| ≤
        C_G * M1 * ‖w‖ := by
      rw [abs_mul]
      calc |G _| * |D1ψ φ δ _ w| ≤ C_G * (M1 * ‖w‖) := mul_le_mul (hG_bd _) (hM1 _ w) (abs_nonneg _) hCG
        _ = C_G * M1 * ‖w‖ := by ring
    have h_exp : Real.exp (ψ (x + Real.sqrt (1 - r) • w)) ≤
        Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (A_b * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hψlip (x + Real.sqrt (1 - r) • w) 0)).2
      rw [sub_zero] at h1
      have h2 : ψ 0 ≤ |ψ 0| := le_abs_self _
      have hn : ‖x + Real.sqrt (1 - r) • w‖ ≤ ‖x‖ + s_max * ‖w‖ := by
        calc ‖x + Real.sqrt (1 - r) • w‖ ≤ ‖x‖ + ‖Real.sqrt (1 - r) • w‖ := norm_add_le _ _
          _ = ‖x‖ + Real.sqrt (1 - r) * ‖w‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ ‖x‖ + s_max * ‖w‖ := by gcongr
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h_mid : |DG (x + Real.sqrt (1 - r) • w) w +
        G (x + Real.sqrt (1 - r) • w) * D1ψ φ δ (x + Real.sqrt (1 - r) • w) w| ≤
        ((d : ℝ) * C_G + C_G * M1) * ‖w‖ := by
      calc |DG _ w + G _ * D1ψ φ δ _ w| ≤ |DG _ w| + |G _ * D1ψ φ δ _ w| := abs_add_le _ _
        _ ≤ (d : ℝ) * C_G * ‖w‖ + C_G * M1 * ‖w‖ := add_le_add h_DG_bd h_GD1_bd
        _ = ((d : ℝ) * C_G + C_G * M1) * ‖w‖ := by ring
    calc |-(1 / (2 * Real.sqrt (1 - r)))| * |DG _ w + G _ * D1ψ φ δ _ w| * Real.exp (ψ _)
        ≤ (1 / (2 * Real.sqrt r0)) * (((d : ℝ) * C_G + C_G * M1) * ‖w‖) *
            (Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (A_b * ‖w‖)) :=
          mul_le_mul (mul_le_mul h_pre h_mid (abs_nonneg _) (by positivity))
            h_exp (Real.exp_pos _).le (by positivity)
      _ = bound w := by dsimp [bound, C_b]; ring
  have h_diff : ∀ w : EuclideanSpace ℝ (Fin d), ∀ r ∈ Metric.ball t r0,
      HasDerivAt (fun r' => F r' w) (F' r w) r := by
    intro w r hr
    have hr1 : 0 < 1 - r := lt_trans hr0 (h_ball r hr).1
    have hsqrt_d : HasDerivAt (fun r' => Real.sqrt (1 - r')) (-(1 / (2 * Real.sqrt (1 - r)))) r := by
      have hd := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).sqrt hr1.ne'
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; ring
    set y := x + Real.sqrt (1 - r) • w
    have hG_at : HasDerivAt (fun s : ℝ => G (x + s • w)) (DG y w) (Real.sqrt (1 - r)) := by
      have h1 := (hG_deriv y w).comp_of_eq (Real.sqrt (1 - r))
        ((hasDerivAt_id (Real.sqrt (1 - r))).sub_const (Real.sqrt (1 - r)))
        (sub_self _).symm
      rw [mul_one] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp only [Function.comp_def, y]
      congr 1; simp only [id_eq, sub_smul]; abel
    have hψ_at : HasDerivAt (fun s : ℝ => ψ (x + s • w)) (D1ψ φ δ y w) (Real.sqrt (1 - r)) := by
      exact hasDerivAt_phiMoll hφc.measurable hlin_φ hδ x w (Real.sqrt (1 - r))
    have hG_r := hG_at.comp r hsqrt_d
    have hψ_r := hψ_at.comp r hsqrt_d
    refine (hG_r.mul hψ_r.exp).congr_deriv ?_
    dsimp only [F', Function.comp_def, y]; ring
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hr0)
    hF_meas hF_int hF'_meas (ae_of_all _ h_bound) h_bound_int (ae_of_all _ h_diff)).2
  refine h_main.congr_deriv ?_
  have h1t : 0 < 1 - t := by linarith
  have hs1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
  have h_sum_eq : (fun w : EuclideanSpace ℝ (Fin d) => F' t w) = fun w =>
      (-(1 / (2 * Real.sqrt (1 - t)))) * ∑ i : Fin d, w.ofLp i *
        ((DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          G (x + Real.sqrt (1 - t) • w) *
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w))) := by
    ext w
    dsimp only [F']
    rw [hDG_sum _ w, D1ψ_sum_basis hφc.measurable hlin_φ hδ _ w, Finset.mul_sum,
      ← Finset.sum_add_distrib, mul_assoc (-(1 / (2 * Real.sqrt (1 - t)))),
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h_sum_eq, integral_const_mul]
  have h_int_coord : ∀ i : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      w.ofLp i * ((DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
        G (x + Real.sqrt (1 - t) • w) *
          D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w)))) (stdGaussian _) := by
    intro i
    have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) =>
        w.ofLp i * ((DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          G (x + Real.sqrt (1 - t) • w) *
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w)))) :=
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((((hDGc i).comp (continuous_add_smul _ _)).add
          ((hGc.comp (continuous_add_smul _ _)).mul
          ((hD1c i).comp (continuous_add_smul _ _)))).mul
          (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _))))).measurable
    refine ((integrable_norm_pow_mul_exp_stdGaussian d 1 (K * Real.sqrt (1 - t))).const_mul
      ((C_G + C_G * M1) * Real.exp (|ψ 0| + K * ‖x‖))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hwi : |w.ofLp i| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
    have h_e1 : ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    have h_pre : |DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
        G (x + Real.sqrt (1 - t) • w) *
          D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤
        C_G + C_G * M1 := by
      calc |DG _ _ + G _ * D1ψ φ δ _ _|
          ≤ |DG _ _| + |G _ * D1ψ φ δ _ _| := abs_add_le _ _
        _ = |DG _ _| + |G _| * |D1ψ φ δ _ _| := by rw [abs_mul]
        _ ≤ C_G + C_G * (M1 * ‖EuclideanSpace.basisFun (Fin d) ℝ i‖) := by
            gcongr; exact hDG_bd i _; exact hG_bd _; exact hM1 _ _
        _ = C_G + C_G * M1 := by rw [h_e1, mul_one]
    have h_exp : Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ≤
        Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hψlip (x + Real.sqrt (1 - t) • w) 0)).2
      rw [sub_zero] at h1
      have h2 : ψ 0 ≤ |ψ 0| := le_abs_self _
      have hn : ‖x + Real.sqrt (1 - t) • w‖ ≤ ‖x‖ + Real.sqrt (1 - t) * ‖w‖ := by
        calc ‖x + Real.sqrt (1 - t) • w‖ ≤ ‖x‖ + ‖Real.sqrt (1 - t) • w‖ := norm_add_le _ _
          _ = ‖x‖ + Real.sqrt (1 - t) * ‖w‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith
    calc |w.ofLp i| * (|DG _ _ + G _ * D1ψ φ δ _ _| * Real.exp (ψ _))
        ≤ ‖w‖ * ((C_G + C_G * M1) * (Real.exp (|ψ 0| + K * ‖x‖) *
            Real.exp (K * Real.sqrt (1 - t) * ‖w‖))) :=
          mul_le_mul hwi (mul_le_mul h_pre h_exp (Real.exp_pos _).le (by positivity))
            (by positivity) (norm_nonneg w)
      _ = (C_G + C_G * M1) * Real.exp (|ψ 0| + K * ‖x‖) *
            (‖w‖ ^ 1 * Real.exp (K * Real.sqrt (1 - t) * ‖w‖)) := by
          rw [pow_one]; ring
  rw [integral_finsetSum _ fun i _ => h_int_coord i]
  have h_ibp : ∀ i : Fin d,
      ∫ w : EuclideanSpace ℝ (Fin d),
        w.ofLp i * ((DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          G (x + Real.sqrt (1 - t) • w) *
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w))) ∂(stdGaussian _) =
      Real.sqrt (1 - t) * ∫ w : EuclideanSpace ℝ (Fin d),
        (D2G (x + Real.sqrt (1 - t) • w) i +
          2 * DG (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) *
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          G (x + Real.sqrt (1 - t) • w) *
            (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
              (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
              (D1ψ φ δ (x + Real.sqrt (1 - t) • w)
                (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2)) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _) := by
    intro i
    set ei := EuclideanSpace.basisFun (Fin d) ℝ i
    have hei : ‖ei‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    let Fi : EuclideanSpace ℝ (Fin d) → ℝ := fun w =>
      (DG (x + Real.sqrt (1 - t) • w) ei +
        G (x + Real.sqrt (1 - t) • w) * D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w))
    let dFi : EuclideanSpace ℝ (Fin d) → ℝ := fun w =>
      Real.sqrt (1 - t) *
        (D2G (x + Real.sqrt (1 - t) • w) i +
          2 * DG (x + Real.sqrt (1 - t) • w) ei * D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei +
          G (x + Real.sqrt (1 - t) • w) *
            (D2ψ φ δ (x + Real.sqrt (1 - t) • w) ei ei +
              (D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei) ^ 2)) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w))
    have hFi_m : Measurable Fi :=
      ((((hDGc i).comp (continuous_add_smul _ _)).add
        ((hGc.comp (continuous_add_smul _ _)).mul
        ((hD1c i).comp (continuous_add_smul _ _)))).mul
        (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).measurable
    have hdFi_m : Measurable dFi :=
      ((((((hD2Gc i).comp (continuous_add_smul _ _)).add
        ((((hDGc i).comp (continuous_add_smul _ _)).const_mul 2).mul
        ((hD1c i).comp (continuous_add_smul _ _)))).add
        ((hGc.comp (continuous_add_smul _ _)).mul
        (((hD2c i).comp (continuous_add_smul _ _)).add
          (((hD1c i).comp (continuous_add_smul _ _)).pow 2)))).const_mul
        (Real.sqrt (1 - t))).mul
        (Real.continuous_exp.comp (hψc.comp (continuous_add_smul _ _)))).measurable
    have h_deriv_Fi : ∀ w, HasDerivAt (fun s : ℝ => Fi (w + s • ei)) (dFi w) 0 := by
      intro w
      set y := x + Real.sqrt (1 - t) • w
      have h_lin : ∀ s : ℝ, x + Real.sqrt (1 - t) • (w + s • ei) = y + (Real.sqrt (1 - t) * s) • ei := by
        intro s; dsimp only [y]; rw [smul_add, smul_smul]; abel
      have hchain : ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ),
          HasDerivAt (fun s : ℝ => H (y + s • ei)) v 0 →
          HasDerivAt (fun s : ℝ => H (x + Real.sqrt (1 - t) • (w + s • ei))) (Real.sqrt (1 - t) * v) 0 := by
        intro H v hH
        have h1 := hH.comp_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt (1 - t))) (mul_zero _).symm
        have h2 : HasDerivAt (fun s : ℝ => H (x + Real.sqrt (1 - t) • (w + s • ei)))
            (Real.sqrt (1 - t) * v) 0 := by
          refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv
            (by rw [mul_one, mul_comm])
          dsimp only [Function.comp_def, id_eq]; rw [h_lin s]
        exact h2
      have hd_DG : HasDerivAt (fun s : ℝ => DG (x + Real.sqrt (1 - t) • (w + s • ei)) ei)
          (Real.sqrt (1 - t) * D2G y i) 0 :=
        hchain (fun z => DG z ei) (D2G y i) (hDG_deriv i y)
      have hd_G : HasDerivAt (fun s : ℝ => G (x + Real.sqrt (1 - t) • (w + s • ei)))
          (Real.sqrt (1 - t) * DG y ei) 0 :=
        hchain G (DG y ei) (hG_deriv y ei)
      have hd_D1 : HasDerivAt (fun s : ℝ => D1ψ φ δ (x + Real.sqrt (1 - t) • (w + s • ei)) ei)
          (Real.sqrt (1 - t) * D2ψ φ δ y ei ei) 0 :=
        hchain (fun z => D1ψ φ δ z ei) (D2ψ φ δ y ei ei) (by
          simpa using hasDerivAt_D1ψ hφc.measurable hlin_φ hδ y ei ei 0)
      have hd_ψ : HasDerivAt (fun s : ℝ => ψ (x + Real.sqrt (1 - t) • (w + s • ei)))
          (Real.sqrt (1 - t) * D1ψ φ δ y ei) 0 :=
        hchain ψ (D1ψ φ δ y ei) (by
          simpa using hasDerivAt_phiMoll hφc.measurable hlin_φ hδ y ei 0)
      refine ((hd_DG.add (hd_G.mul hd_D1)).mul hd_ψ.exp).congr_deriv ?_
      simp only [Pi.add_apply, Pi.mul_apply, zero_smul, add_zero, dFi, y]
      ring
    have h_bd : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w, |Fi w| ≤ C * Real.exp (A * ‖w‖) ∧
        |dFi w| ≤ C * Real.exp (A * ‖w‖) := by
      let C_poly : ℝ := (C_G + C_G * M1) + Real.sqrt (1 - t) *
        (C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2))
      refine ⟨C_poly * Real.exp (|ψ 0| + K * ‖x‖), K * Real.sqrt (1 - t), by positivity, by positivity,
        fun w => ?_⟩
      have h_exp : Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ≤
          Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := (abs_le.mp (hψlip (x + Real.sqrt (1 - t) • w) 0)).2
        rw [sub_zero] at h1
        have h2 : ψ 0 ≤ |ψ 0| := le_abs_self _
        have hn : ‖x + Real.sqrt (1 - t) • w‖ ≤ ‖x‖ + Real.sqrt (1 - t) * ‖w‖ := by
          calc ‖x + Real.sqrt (1 - t) • w‖ ≤ ‖x‖ + ‖Real.sqrt (1 - t) • w‖ := norm_add_le _ _
            _ = ‖x‖ + Real.sqrt (1 - t) * ‖w‖ := by
                rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith
      have hF_pre : |DG (x + Real.sqrt (1 - t) • w) ei +
          G (x + Real.sqrt (1 - t) • w) * D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei| ≤ C_G + C_G * M1 := by
        calc |DG _ ei + G _ * D1ψ φ δ _ ei| ≤ |DG _ ei| + |G _| * |D1ψ φ δ _ ei| := by
              simpa only [abs_mul] using (abs_add_le _ _).trans_eq (by rw [abs_mul])
          _ ≤ C_G + C_G * (M1 * ‖ei‖) := by gcongr; exact hDG_bd i _; exact hG_bd _; exact hM1 _ _
          _ = C_G + C_G * M1 := by rw [hei, mul_one]
      have hdF_pre : |Real.sqrt (1 - t) *
          (D2G (x + Real.sqrt (1 - t) • w) i +
            2 * DG (x + Real.sqrt (1 - t) • w) ei * D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei +
            G (x + Real.sqrt (1 - t) • w) *
              (D2ψ φ δ (x + Real.sqrt (1 - t) • w) ei ei +
                (D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei) ^ 2))| ≤
          Real.sqrt (1 - t) * (C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2)) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hm1 : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei| ≤ M1 := by
          unfold D1ψ
          exact (hM1 (x + Real.sqrt (1 - t) • w) ei).trans_eq (by rw [hei, mul_one])
        have hm2 : |D2ψ φ δ (x + Real.sqrt (1 - t) • w) ei ei| ≤ M2 := by
          unfold D2ψ
          exact (hM2 (x + Real.sqrt (1 - t) • w) ei ei).trans_eq (by rw [hei, mul_one, mul_one])
        have t1 := abs_add_le (D2G (x + Real.sqrt (1 - t) • w) i +
          2 * DG (x + Real.sqrt (1 - t) • w) ei * D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei)
          (G (x + Real.sqrt (1 - t) • w) *
            (D2ψ φ δ (x + Real.sqrt (1 - t) • w) ei ei +
              (D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei) ^ 2))
        have t2 := abs_add_le (D2G (x + Real.sqrt (1 - t) • w) i)
          (2 * DG (x + Real.sqrt (1 - t) • w) ei * D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei)
        have t3 := abs_add_le (D2ψ φ δ (x + Real.sqrt (1 - t) • w) ei ei)
          ((D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei) ^ 2)
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t2
        rw [abs_mul] at t1
        rw [abs_sq] at t3
        have hsq : D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei ^ 2 ≤ M1 ^ 2 := by
          rw [← sq_abs]; gcongr
        have hd2g : |D2G (x + Real.sqrt (1 - t) • w) i| ≤ C_G := hD2G_bd i _
        have hdg : |DG (x + Real.sqrt (1 - t) • w) ei| ≤ C_G := hDG_bd i _
        have hg : |G (x + Real.sqrt (1 - t) • w)| ≤ C_G := hG_bd _
        have hp1 : |DG (x + Real.sqrt (1 - t) • w) ei| *
            |D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei| ≤ C_G * M1 :=
          mul_le_mul hdg hm1 (abs_nonneg _) hCG
        have hp2 : |G (x + Real.sqrt (1 - t) • w)| *
            |D2ψ φ δ (x + Real.sqrt (1 - t) • w) ei ei +
              (D1ψ φ δ (x + Real.sqrt (1 - t) • w) ei) ^ 2| ≤ C_G * (M2 + M1 ^ 2) :=
          mul_le_mul hg (by linarith) (abs_nonneg _) hCG
        linarith
      refine ⟨?_, ?_⟩
      · dsimp only [Fi]
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        calc |DG _ ei + G _ * D1ψ φ δ _ ei| * Real.exp (ψ _)
            ≤ (C_G + C_G * M1) * Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
              rw [mul_assoc (C_G + C_G * M1)]
              exact mul_le_mul hF_pre h_exp (Real.exp_pos _).le (by positivity)
          _ ≤ C_poly * Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
                (Real.exp_pos _).le
              dsimp [C_poly]
              linarith [show 0 ≤ Real.sqrt (1 - t) *
                (C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2)) by positivity]
      · dsimp only [dFi]
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        calc |Real.sqrt (1 - t) * _| * Real.exp (ψ _)
            ≤ (Real.sqrt (1 - t) * (C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2))) *
                Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
              rw [mul_assoc (Real.sqrt (1 - t) * _)]
              exact mul_le_mul hdF_pre h_exp (Real.exp_pos _).le (by positivity)
          _ ≤ C_poly * Real.exp (|ψ 0| + K * ‖x‖) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
                (Real.exp_pos _).le
              dsimp [C_poly]; linarith [show 0 ≤ C_G + C_G * M1 by positivity]
    have h_eq := integral_coord_mul_eq_integral_deriv_stdGaussian i Fi dFi hFi_m hdFi_m h_deriv_Fi h_bd
    change ∫ w, w.ofLp i * Fi w ∂(stdGaussian _) = ∫ w, dFi w ∂(stdGaussian _) at h_eq
    rw [h_eq]
    dsimp only [dFi]
    simp_rw [mul_assoc]
    exact integral_const_mul (Real.sqrt (1 - t)) _
  simp_rw [h_ibp, ← Finset.mul_sum]
  rw [← mul_assoc, show (-(1 / (2 * Real.sqrt (1 - t)))) * Real.sqrt (1 - t) = -(1 / 2 : ℝ) by
    field_simp [hs1t.ne']]

/-! #### Value function derivatives, uniform bounds, PDE, and 1-step Taylor bound -/

lemma abs_integral_mul_exp_le {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψc : Continuous ψ) {K : ℝ} (hK : 0 ≤ K) (hlin : ∀ z, |ψ z| ≤ K * (1 + ‖z‖))
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (_hHc : Continuous H) {B : ℝ} (_hB : 0 ≤ B)
    (hH : ∀ y, |H y| ≤ B) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |∫ w : EuclideanSpace ℝ (Fin d), H (x + Real.sqrt (1 - t) • w) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)| ≤
      B * vLam ψ 1 t x := by
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (1 * ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) :=
    integrable_exp_mul_lip_stdGaussian hψc hK hlin 1 (Real.sqrt (1 - t)) x
  have hint_b : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      B * Real.exp (ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    simpa only [one_mul] using hint_exp.const_mul B
  calc |∫ w, H (x + Real.sqrt (1 - t) • w) * Real.exp (ψ (x + Real.sqrt (1 - t) • w))
          ∂(stdGaussian _)|
      ≤ ∫ w, |H (x + Real.sqrt (1 - t) • w) * Real.exp (ψ (x + Real.sqrt (1 - t) • w))|
          ∂(stdGaussian _) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun w => H (x + Real.sqrt (1 - t) • w) * Real.exp (ψ (x + Real.sqrt (1 - t) • w)))
    _ ≤ ∫ w, B * Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint_b
          (ae_of_all _ fun w => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hH _) (Real.exp_pos _).le
    _ = B * vLam ψ 1 t x := by
        unfold vLam
        simp only [one_mul, integral_const_mul]

noncomputable def vVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vLam (phiMoll φ δ) 1 t x

noncomputable def uVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  uLam (phiMoll φ δ) 1 t x

noncomputable def v1Val {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x h1 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d),
    D1ψ φ δ (x + Real.sqrt (1 - t) • w) h1 *
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)

noncomputable def v2Val {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d),
    (D2ψ φ δ (x + Real.sqrt (1 - t) • w) h1 h2 +
      D1ψ φ δ (x + Real.sqrt (1 - t) • w) h1 * D1ψ φ δ (x + Real.sqrt (1 - t) • w) h2) *
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)

noncomputable def v3Val {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x h1 h2 h3 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d),
    (D3ψ φ δ (x + Real.sqrt (1 - t) • w) h1 h2 h3 +
      D2ψ φ δ (x + Real.sqrt (1 - t) • w) h1 h2 * D1ψ φ δ (x + Real.sqrt (1 - t) • w) h3 +
      D2ψ φ δ (x + Real.sqrt (1 - t) • w) h1 h3 * D1ψ φ δ (x + Real.sqrt (1 - t) • w) h2 +
      D1ψ φ δ (x + Real.sqrt (1 - t) • w) h1 * D2ψ φ δ (x + Real.sqrt (1 - t) • w) h2 h3 +
      D1ψ φ δ (x + Real.sqrt (1 - t) • w) h1 * D1ψ φ δ (x + Real.sqrt (1 - t) • w) h2 *
        D1ψ φ δ (x + Real.sqrt (1 - t) • w) h3) *
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)

noncomputable def G1_t {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ j : Fin d,
    (D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
      (D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2)

noncomputable def DG1_t {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (y h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ j : Fin d,
    (D3ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) h +
      2 * D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) *
        D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) h)

noncomputable def D2G1_t {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  -(1 / 2 : ℝ) * ∑ j : Fin d,
    (D4ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
      2 * (D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2 +
      2 * D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) *
        D3ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j)
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i))

noncomputable def vtVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d),
    G1_t φ δ (x + Real.sqrt (1 - t) • w) *
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)

noncomputable def vttVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
    (D2G1_t φ δ (x + Real.sqrt (1 - t) • w) i +
      2 * DG1_t φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) *
        D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
      G1_t φ δ (x + Real.sqrt (1 - t) • w) *
        (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          (D1ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2)) *
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)

noncomputable def D1uVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x h1 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v1Val φ δ t x h1 / vVal φ δ t x

noncomputable def gradUVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) •
    EuclideanSpace.basisFun (Fin d) ℝ i

noncomputable def D2uVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x h1 h2 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v2Val φ δ t x h1 h2 / vVal φ δ t x -
    (v1Val φ δ t x h1 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x)

noncomputable def D3uVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x h1 h2 h3 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v3Val φ δ t x h1 h2 h3 / vVal φ δ t x -
    (v2Val φ δ t x h1 h2 * v1Val φ δ t x h3 +
      v2Val φ δ t x h1 h3 * v1Val φ δ t x h2 +
      v1Val φ δ t x h1 * v2Val φ δ t x h2 h3) / (vVal φ δ t x) ^ 2 +
    2 * (v1Val φ δ t x h1 * v1Val φ δ t x h2 * v1Val φ δ t x h3) / (vVal φ δ t x) ^ 3

noncomputable def utVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vtVal φ δ t x / vVal φ δ t x

noncomputable def uttVal {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  vttVal φ δ t x / vVal φ δ t x - (vtVal φ δ t x / vVal φ δ t x) ^ 2

lemma continuous_exp_integral_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (_hδ : 0 < δ) {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hHc : Continuous H) {B : ℝ} (hB : 0 ≤ B) (hH : ∀ y, |H y| ≤ B) (t : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      ∫ w : EuclideanSpace ℝ (Fin d),
        H (x + Real.sqrt (1 - t) • w) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)) := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip : ∀ a b, |ψ a - ψ b| ≤ K * ‖a - b‖ := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  refine continuousAt_of_dominated
    (F := fun x w => H (x + Real.sqrt (1 - t) • w) * Real.exp (ψ (x + Real.sqrt (1 - t) • w)))
    (bound := fun w => B * Real.exp (|ψ 0| + K * (‖x0‖ + 1)) *
      Real.exp (K * Real.sqrt (1 - t) * ‖w‖))
    (Filter.Eventually.of_forall fun x =>
      ((hHc.comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable)
    ?_ ((integrable_exp_mul_norm_stdGaussian d (K * Real.sqrt (1 - t))).const_mul _) ?_
  · refine Filter.Eventually.mono (Metric.ball_mem_nhds x0 zero_lt_one) fun x hx => ae_of_all _ fun w => ?_
    rw [dist_eq_norm] at hx
    have hx_n : ‖x‖ ≤ ‖x0‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x0
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h_exp : Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ≤
        Real.exp (|ψ 0| + K * (‖x0‖ + 1)) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hψlip (x + Real.sqrt (1 - t) • w) 0)).2
      rw [sub_zero] at h1
      have h2 : ψ 0 ≤ |ψ 0| := le_abs_self _
      have hn : ‖x + Real.sqrt (1 - t) • w‖ ≤ ‖x0‖ + 1 + Real.sqrt (1 - t) * ‖w‖ := by
        calc ‖x + Real.sqrt (1 - t) • w‖ ≤ ‖x‖ + ‖Real.sqrt (1 - t) • w‖ := norm_add_le _ _
          _ = ‖x‖ + Real.sqrt (1 - t) * ‖w‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ ‖x0‖ + 1 + Real.sqrt (1 - t) * ‖w‖ := by gcongr
      nlinarith
    calc |H (x + Real.sqrt (1 - t) • w)| * Real.exp (ψ (x + Real.sqrt (1 - t) • w))
        ≤ B * (Real.exp (|ψ 0| + K * (‖x0‖ + 1)) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖)) :=
          mul_le_mul (hH _) h_exp (Real.exp_pos _).le hB
      _ = B * Real.exp (|ψ 0| + K * (‖x0‖ + 1)) * Real.exp (K * Real.sqrt (1 - t) * ‖w‖) := by
          ring
  · filter_upwards with w
    exact ((hHc.comp (continuous_id.add continuous_const)).mul
      (Real.continuous_exp.comp (hψc.comp (continuous_id.add continuous_const)))).continuousAt

lemma vVal_pos {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (δ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < vVal φ δ t x := by
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous (phiMoll φ δ) := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |phiMoll φ δ z| ≤ (K + |phiMoll φ δ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (phiMoll φ δ 0),
      abs_sub_abs_le_abs_sub (phiMoll φ δ z) (phiMoll φ δ 0)]
  exact vLam_pos hψc (by positivity) hψlin 1 t x

lemma pde_uVal {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    utVal φ δ t x + (1 / 2 : ℝ) * ∑ i : Fin d,
        D2uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
      (1 / 2 : ℝ) * ‖gradUVal φ δ t x‖ ^ 2 = 0 := by
  have hv_pos : 0 < vVal φ δ t x := vVal_pos hφc hK hlip δ t x
  have hv_ne : vVal φ δ t x ≠ 0 := hv_pos.ne'
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z
    have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨M1, M2, _, _, hM1_nn, hM2_nn, _, _, hM1, hM2, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : ∀ i : Fin d, Continuous (fun y => D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ _)
  have hD2c : ∀ i : Fin d, Continuous (fun y => D2ψ φ δ y
      (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ _ _)
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    simpa only [one_mul] using integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) x
  have hint_term : ∀ j : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
        (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    intro j
    have hei : ‖EuclideanSpace.basisFun (Fin d) ℝ j‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    refine (hint_exp.const_mul (M2 + M1 ^ 2)).mono'
      ((((hD2c j).comp (continuous_add_smul _ _)).add
        (((hD1c j).comp (continuous_add_smul _ _)).pow 2)).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hm1 : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ M1 := by
      unfold D1ψ
      exact (hM1 (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)).trans_eq
        (by rw [hei, mul_one])
    have hm2 : |D2ψ φ δ (x + Real.sqrt (1 - t) • w)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ M2 := by
      unfold D2ψ
      exact (hM2 (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ j)).trans_eq (by rw [hei, mul_one, mul_one])
    refine (abs_add_le _ _).trans ?_
    rw [abs_sq, ← sq_abs]
    exact add_le_add hm2 (pow_le_pow_left₀ (abs_nonneg _) hm1 2)
  have h_vt_eq : vtVal φ δ t x = -(1 / 2 : ℝ) * ∑ j : Fin d,
      v2Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) := by
    unfold vtVal v2Val G1_t
    have h_fn : (fun w : EuclideanSpace ℝ (Fin d) =>
        (-(1 / 2 : ℝ) * ∑ j : Fin d,
          (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2)) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w))) =
        fun w => -(1 / 2 : ℝ) * ∑ j : Fin d,
          (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j) *
              D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) *
            Real.exp (ψ (x + Real.sqrt (1 - t) • w)) := by
      ext w
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq]
    rw [h_fn, integral_const_mul, integral_finsetSum]
    intro j _
    simpa only [sq] using hint_term j
  have h_grad_sq : ‖gradUVal φ δ t x‖ ^ 2 = ∑ i : Fin d,
      (D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold gradUVal
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  rw [h_grad_sq]
  unfold utVal D2uVal D1uVal
  rw [h_vt_eq]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [show (-(1 / 2 : ℝ) * ∑ j : Fin d,
        v2Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j)) /
        vVal φ δ t x +
      (1 / 2 : ℝ) * ((∑ i : Fin d, v2Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i)) / vVal φ δ t x -
        ∑ i : Fin d, (v1Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) / vVal φ δ t x) *
          (v1Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) / vVal φ δ t x)) +
      (1 / 2 : ℝ) * ∑ i : Fin d, (v1Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) / vVal φ δ t x) ^ 2 = 0 by
    simp only [sq]; ring]

lemma hasDerivAt_vVal_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => vVal φ δ t (x + r • h)) (v1Val φ δ t (x + s • h) h) s := by
  have hd := hasDerivAt_x_stdGaussian hφc hK hlip hδ (H := fun _ => (1 : ℝ)) (DH := fun _ => 0)
    continuous_const continuous_const zero_le_one le_rfl (fun _ => by norm_num)
    (fun _ => by norm_num) h (fun _ => hasDerivAt_const 0 (1 : ℝ)) t x s
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · dsimp only [vVal, vLam]
    simp only [one_mul]
  · dsimp only [v1Val]
    simp only [zero_add, one_mul]

lemma hasDerivAt_v1Val_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h1 h2 : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => v1Val φ δ t (x + r • h2) h1) (v2Val φ δ t (x + s • h2) h1 h2) s := by
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  obtain ⟨M1, M2, _, _, hM1_nn, hM2_nn, _, _, hM1, hM2, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : Continuous (fun y => D1ψ φ δ y h1) :=
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ h1)
  have hD2c : Continuous (fun y => D2ψ φ δ y h1 h2) :=
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ h1 h2)
  have hd := hasDerivAt_x_stdGaussian hφc hK hlip hδ
    (H := fun y => D1ψ φ δ y h1) (DH := fun y => D2ψ φ δ y h1 h2)
    hD1c hD2c (by positivity) (by positivity)
    (fun y => hM1 y h1) (fun y => hM2 y h1 h2) h2
    (fun y => by simpa using hasDerivAt_D1ψ hφc.measurable hlin_φ hδ y h1 h2 0) t x s
  exact hd

lemma hasDerivAt_v2Val_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h1 h2 h3 : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => v2Val φ δ t (x + r • h3) h1 h2)
      (v3Val φ δ t (x + s • h3) h1 h2 h3) s := by
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  obtain ⟨M1, M2, M3, _, hM1_nn, hM2_nn, hM3_nn, _, hM1, hM2, hM3, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : ∀ h, Continuous (fun y => D1ψ φ δ y h) := fun h =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ h)
  have hD2c : ∀ ha hb, Continuous (fun y => D2ψ φ δ y ha hb) := fun ha hb =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ ha hb)
  have hD3c : Continuous (fun y => D3ψ φ δ y h1 h2 h3) :=
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP3; fun_prop) (kerP3_bound hδ h1 h2 h3)
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun y => D2ψ φ δ y h1 h2 + D1ψ φ δ y h1 * D1ψ φ δ y h2
  let DH : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    D3ψ φ δ y h1 h2 h3 + D2ψ φ δ y h1 h3 * D1ψ φ δ y h2 + D1ψ φ δ y h1 * D2ψ φ δ y h2 h3
  have hH_bd : ∀ y, |H y| ≤ (M2 + M1 ^ 2) * (‖h1‖ * ‖h2‖) := by
    intro y
    have t1 := abs_add_le (D2ψ φ δ y h1 h2) (D1ψ φ δ y h1 * D1ψ φ δ y h2)
    rw [abs_mul] at t1
    have a1 : |D1ψ φ δ y h1| ≤ M1 * ‖h1‖ := hM1 y h1
    have a2 : |D1ψ φ δ y h2| ≤ M1 * ‖h2‖ := hM1 y h2
    have a12 : |D2ψ φ δ y h1 h2| ≤ M2 * ‖h1‖ * ‖h2‖ := hM2 y h1 h2
    have hp : |D1ψ φ δ y h1| * |D1ψ φ δ y h2| ≤ (M1 * ‖h1‖) * (M1 * ‖h2‖) :=
      mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    dsimp only [H]; linarith
  have hDH_bd : ∀ y, |DH y| ≤ (M3 + 2 * M2 * M1) * (‖h1‖ * ‖h2‖ * ‖h3‖) := by
    intro y
    have t1 := abs_add_le (D3ψ φ δ y h1 h2 h3 + D2ψ φ δ y h1 h3 * D1ψ φ δ y h2)
      (D1ψ φ δ y h1 * D2ψ φ δ y h2 h3)
    have t2 := abs_add_le (D3ψ φ δ y h1 h2 h3) (D2ψ φ δ y h1 h3 * D1ψ φ δ y h2)
    rw [abs_mul] at t1 t2
    have a1 : |D1ψ φ δ y h1| ≤ M1 * ‖h1‖ := hM1 y h1
    have a2 : |D1ψ φ δ y h2| ≤ M1 * ‖h2‖ := hM1 y h2
    have a13 : |D2ψ φ δ y h1 h3| ≤ M2 * ‖h1‖ * ‖h3‖ := hM2 y h1 h3
    have a23 : |D2ψ φ δ y h2 h3| ≤ M2 * ‖h2‖ * ‖h3‖ := hM2 y h2 h3
    have a123 : |D3ψ φ δ y h1 h2 h3| ≤ M3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := hM3 y h1 h2 h3
    have hp1 : |D2ψ φ δ y h1 h3| * |D1ψ φ δ y h2| ≤ (M2 * ‖h1‖ * ‖h3‖) * (M1 * ‖h2‖) :=
      mul_le_mul a13 a2 (abs_nonneg _) (by positivity)
    have hp2 : |D1ψ φ δ y h1| * |D2ψ φ δ y h2 h3| ≤ (M1 * ‖h1‖) * (M2 * ‖h2‖ * ‖h3‖) :=
      mul_le_mul a1 a23 (abs_nonneg _) (by positivity)
    dsimp only [DH]; linarith
  have hd := hasDerivAt_x_stdGaussian hφc hK hlip hδ (H := H) (DH := DH)
    ((hD2c h1 h2).add ((hD1c h1).mul (hD1c h2)))
    ((hD3c.add ((hD2c h1 h3).mul (hD1c h2))).add ((hD1c h1).mul (hD2c h2 h3)))
    (by positivity) (by positivity) hH_bd hDH_bd h3
    (fun y => by
      have d12 := hasDerivAt_D2ψ hφc.measurable hlin_φ hδ y h1 h2 h3 0
      have d1 := hasDerivAt_D1ψ hφc.measurable hlin_φ hδ y h1 h3 0
      have d2 := hasDerivAt_D1ψ hφc.measurable hlin_φ hδ y h2 h3 0
      refine ((d12.add (d1.mul d2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      simp only [zero_smul, add_zero]; dsimp only [DH]; ring) t x s
  refine hd.congr_deriv ?_
  dsimp only [v3Val, DH, H]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  ring

lemma hasDerivAt_uVal_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => uVal φ δ t (x + r • h)) (D1uVal φ δ t (x + s • h) h) s := by
  have hv_pos := vVal_pos hφc hK hlip δ t (x + s • h)
  have hd := (hasDerivAt_vVal_x hφc hK hlip hδ t x h s).log hv_pos.ne'
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · dsimp only [uVal, uLam, vVal]; simp only [one_div, inv_one, one_mul]
  · dsimp only [D1uVal]

lemma hasDerivAt_D1uVal_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h1 h2 : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => D1uVal φ δ t (x + r • h2) h1)
      (D2uVal φ δ t (x + s • h2) h1 h2) s := by
  have hv_pos := vVal_pos hφc hK hlip δ t (x + s • h2)
  have hd1 := hasDerivAt_v1Val_x hφc hK hlip hδ t x h1 h2 s
  have hd0 := hasDerivAt_vVal_x hφc hK hlip hδ t x h2 s
  have hd := hd1.div hd0 hv_pos.ne'
  refine hd.congr_deriv ?_
  dsimp only [D2uVal]
  have hv_ne := hv_pos.ne'
  field_simp [hv_ne]

lemma hasDerivAt_D2uVal_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h1 h2 h3 : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => D2uVal φ δ t (x + r • h3) h1 h2)
      (D3uVal φ δ t (x + s • h3) h1 h2 h3) s := by
  have hv_pos := vVal_pos hφc hK hlip δ t (x + s • h3)
  have hv_ne := hv_pos.ne'
  have hd0 := hasDerivAt_vVal_x hφc hK hlip hδ t x h3 s
  have hd1 := hasDerivAt_v1Val_x hφc hK hlip hδ t x h1 h3 s
  have hd2 := hasDerivAt_v1Val_x hφc hK hlip hδ t x h2 h3 s
  have hd12 := hasDerivAt_v2Val_x hφc hK hlip hδ t x h1 h2 h3 s
  have hq := (hd12.div hd0 hv_ne).sub ((hd1.div hd0 hv_ne).mul (hd2.div hd0 hv_ne))
  refine hq.congr_deriv ?_
  dsimp only [D3uVal]
  simp only [Pi.div_apply]
  field_simp [hv_ne]
  ring

lemma hasDerivAt_uVal_t {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => uVal φ δ r x) (utVal φ δ t x) t := by
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  obtain ⟨M1, M2, _, _, hM1_nn, hM2_nn, _, _, hM1, hM2, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hv_t := hasDerivAt_t_stdGaussian hφc hK hlip hδ
    (G := fun _ => (1 : ℝ)) (DG := fun _ _ => 0) (D2G := fun _ _ => 0)
    continuous_const (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ => by simp) (fun _ _ => hasDerivAt_const 0 (1 : ℝ))
    (fun _ _ => hasDerivAt_const 0 (0 : ℝ))
    zero_le_one (fun _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) ht x
  have hv_pos := vVal_pos hφc hK hlip δ t x
  have hψc : Continuous (phiMoll φ δ) := continuous_of_lip hK (phiMoll_lipschitz hK hlip hlin_φ hφc δ)
  have hψlin : ∀ z, |phiMoll φ δ z| ≤ (K + |phiMoll φ δ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := phiMoll_lipschitz hK hlip hlin_φ hφc δ z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (phiMoll φ δ 0),
      abs_sub_abs_le_abs_sub (phiMoll φ δ z) (phiMoll φ δ 0)]
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    simpa only [one_mul] using integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) x
  have hD1c : ∀ i : Fin d, Continuous (fun y => D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ _)
  have hD2c : ∀ i : Fin d, Continuous (fun y => D2ψ φ δ y
      (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ _ _)
  have hint_j : ∀ j : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
        (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2) *
        Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    intro j
    have hei : ‖EuclideanSpace.basisFun (Fin d) ℝ j‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    refine (hint_exp.const_mul (M2 + M1 ^ 2)).mono'
      ((((hD2c j).comp (continuous_add_smul _ _)).add
        (((hD1c j).comp (continuous_add_smul _ _)).pow 2)).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hm1 : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ M1 := by
      unfold D1ψ
      exact (hM1 (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)).trans_eq
        (by rw [hei, mul_one])
    have hm2 : |D2ψ φ δ (x + Real.sqrt (1 - t) • w)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ M2 := by
      unfold D2ψ
      exact (hM2 (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ j)).trans_eq (by rw [hei, mul_one, mul_one])
    refine (abs_add_le _ _).trans ?_
    rw [abs_sq, ← sq_abs]
    exact add_le_add hm2 (pow_le_pow_left₀ (abs_nonneg _) hm1 2)
  have h_vt_eq : -(1 / 2 : ℝ) * ∑ i : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
        (0 + 2 * 0 * D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          1 * (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2)) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _) = vtVal φ δ t x := by
    unfold vtVal G1_t
    have h_fn : (fun w : EuclideanSpace ℝ (Fin d) =>
        (-(1 / 2 : ℝ) * ∑ j : Fin d,
          (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2)) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))) =
        fun w => -(1 / 2 : ℝ) * ∑ j : Fin d,
          (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2) *
            Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) := by
      ext w; rw [mul_assoc, Finset.sum_mul]
    rw [h_fn, integral_const_mul, integral_finsetSum _ fun j _ => hint_j j]
    congr 1; refine Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun w => by ring)
  have hv_t' : HasDerivAt (fun r : ℝ => vVal φ δ r x) (vtVal φ δ t x) t := by
    refine (hv_t.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv h_vt_eq
    dsimp only [vVal, vLam]; simp only [one_mul]
  have hd := hv_t'.log hv_pos.ne'
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · dsimp only [uVal, uLam, vVal]; simp only [one_div, inv_one, one_mul]
  · dsimp only [utVal]

lemma hasDerivAt_utVal_t {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => utVal φ δ r x) (uttVal φ δ t x) t := by
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  obtain ⟨M1, M2, M3, M4, hM1_nn, hM2_nn, hM3_nn, hM4_nn, hM1, hM2, hM3, hM4⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : ∀ h, Continuous (fun y => D1ψ φ δ y h) := fun h =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ h)
  have hD2c : ∀ ha hb, Continuous (fun y => D2ψ φ δ y ha hb) := fun ha hb =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ ha hb)
  have hD3c : ∀ ha hb hc, Continuous (fun y => D3ψ φ δ y ha hb hc) := fun ha hb hc =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP3; fun_prop) (kerP3_bound hδ ha hb hc)
  have hD4c : ∀ ha hb hc hd, Continuous (fun y => D4ψ φ δ y ha hb hc hd) := fun ha hb hc hd =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP4 kerDP3 kerP3; fun_prop) (kerP4_bound hδ ha hb hc hd)
  have hGc : Continuous (G1_t φ δ) := by
    unfold G1_t
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      (hD2c _ _).add ((hD1c _).pow 2))
  have hDGc : ∀ i : Fin d, Continuous (fun y => DG1_t φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
    intro i; unfold DG1_t
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      (hD3c _ _ _).add ((continuous_const.mul (hD1c _)).mul (hD2c _ _)))
  have hD2Gc : ∀ i : Fin d, Continuous (fun y => D2G1_t φ δ y i) := by
    intro i; unfold D2G1_t
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      ((hD4c _ _ _ _).add (continuous_const.mul ((hD2c _ _).pow 2))).add
        ((continuous_const.mul (hD1c _)).mul (hD3c _ _ _)))
  have hD2_sum : ∀ y ha h, D2ψ φ δ y ha h =
      ∑ i : Fin d, h.ofLp i * D2ψ φ δ y ha (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    intro y ha h
    conv_lhs => rw [← sum_basisFun_eq h]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        rw [D2ψ_comm, ← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin d)),
          D2ψ_smul_left hφc.measurable hlin_φ hδ, zero_mul]
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, D2ψ_comm,
          D2ψ_add_left hφc.measurable hlin_φ hδ, D2ψ_smul_left hφc.measurable hlin_φ hδ,
          D2ψ_comm φ δ y _ ha, D2ψ_comm φ δ y _ ha]
        linarith
  have hD3_sum : ∀ y ha hb h, D3ψ φ δ y ha hb h =
      ∑ i : Fin d, h.ofLp i * D3ψ φ δ y ha hb (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    intro y ha hb h
    conv_lhs => rw [← sum_basisFun_eq h]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        simpa using D3ψ_smul_right hφc.measurable hlin_φ hδ y ha hb 0 0
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, D3ψ_add_right hφc.measurable hlin_φ hδ,
          D3ψ_smul_right hφc.measurable hlin_φ hδ, ih]
  have hDG_sum : ∀ y h, DG1_t φ δ y h =
      ∑ i : Fin d, h.ofLp i * DG1_t φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    intro y h
    unfold DG1_t
    have h_inner : ∑ j : Fin d,
          (D3ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) h +
            2 * D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) *
              D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) h) =
        ∑ i : Fin d, h.ofLp i * ∑ j : Fin d,
          (D3ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j)
              (EuclideanSpace.basisFun (Fin d) ℝ i) +
            2 * D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) *
              D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j)
                (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
      simp_rw [hD3_sum y _ _ h, hD2_sum y _ h, Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have h2 : ∑ j : Fin d, ∑ i : Fin d, 2 * D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) *
            (h.ofLp i * D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j)
              (EuclideanSpace.basisFun (Fin d) ℝ i)) =
          ∑ i : Fin d, ∑ j : Fin d, h.ofLp i *
            (2 * D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j) *
              D2ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ j)
                (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      simp_rw [← mul_add]
    rw [h_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hG_deriv : ∀ y h, HasDerivAt (fun s : ℝ => G1_t φ δ (y + s • h)) (DG1_t φ δ y h) 0 := by
    intro y h
    unfold G1_t DG1_t
    refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul _
    have d2 := hasDerivAt_D2ψ hφc.measurable hlin_φ hδ y
      (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) h 0
    have d1 := hasDerivAt_D1ψ hφc.measurable hlin_φ hδ y
      (EuclideanSpace.basisFun (Fin d) ℝ j) h 0
    have d1sq := d1.pow 2
    refine ((d2.add d1sq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp only [zero_smul, add_zero, Nat.cast_ofNat]; ring
  have hDG_deriv : ∀ i : Fin d, ∀ y,
      HasDerivAt (fun s : ℝ => DG1_t φ δ (y + s • EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i)) (D2G1_t φ δ y i) 0 := by
    intro i y
    set ei := EuclideanSpace.basisFun (Fin d) ℝ i
    unfold DG1_t D2G1_t
    refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul _
    set ej := EuclideanSpace.basisFun (Fin d) ℝ j
    have d3 := hasDerivAt_D3ψ hφc.measurable hlin_φ hδ y ej ej ei ei 0
    have d1 := hasDerivAt_D1ψ hφc.measurable hlin_φ hδ y ej ei 0
    have d2 := hasDerivAt_D2ψ hφc.measurable hlin_φ hδ y ej ei ei 0
    refine ((d3.add ((d1.const_mul 2).mul d2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    simp only [zero_smul, add_zero]; ring
  set C_G : ℝ := (1 / 2 : ℝ) * (d : ℝ) *
    ((M2 + M1 ^ 2) + (M3 + 2 * M1 * M2) + (M4 + 2 * M2 ^ 2 + 2 * M1 * M3)) + 1
  have hCG : 0 ≤ C_G := by positivity
  have hei_norm : ∀ i : Fin d, ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 :=
    fun i => OrthonormalBasis.norm_eq_one _ _
  have hG_bd : ∀ y, |G1_t φ δ y| ≤ C_G := by
    intro y; unfold G1_t
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * |∑ j : Fin d, _| ≤ (1 / 2 : ℝ) * ∑ j : Fin d, |D2ψ φ δ y _ _ + (D1ψ φ δ y _) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, (M2 + M1 ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          set ej := EuclideanSpace.basisFun (Fin d) ℝ j
          have hm1 : |D1ψ φ δ y ej| ≤ M1 := by
            unfold D1ψ; exact (hM1 y ej).trans_eq (by rw [hei_norm j, mul_one])
          have hm2 : |D2ψ φ δ y ej ej| ≤ M2 := by
            unfold D2ψ; exact (hM2 y ej ej).trans_eq (by rw [hei_norm j, mul_one, mul_one])
          refine (abs_add_le (D2ψ φ δ y ej ej) ((D1ψ φ δ y ej) ^ 2)).trans ?_
          rw [abs_sq, ← sq_abs]
          exact add_le_add hm2 (pow_le_pow_left₀ (abs_nonneg _) hm1 2)
      _ ≤ C_G := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [C_G]
          nlinarith [show 0 ≤ M3 + 2 * M1 * M2 + (M4 + 2 * M2 ^ 2 + 2 * M1 * M3) by positivity]
  have hDG_bd : ∀ i : Fin d, ∀ y, |DG1_t φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤ C_G := by
    intro i y; unfold DG1_t
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * |∑ j : Fin d, _| ≤ (1 / 2 : ℝ) * ∑ j : Fin d,
          |D3ψ φ δ y _ _ _ + 2 * D1ψ φ δ y _ * D2ψ φ δ y _ _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, (M3 + 2 * M1 * M2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          set ei := EuclideanSpace.basisFun (Fin d) ℝ i
          set ej := EuclideanSpace.basisFun (Fin d) ℝ j
          have t1 := abs_add_le (D3ψ φ δ y ej ej ei) (2 * D1ψ φ δ y ej * D2ψ φ δ y ej ei)
          rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t1
          have hm1 : |D1ψ φ δ y ej| ≤ M1 := by
            unfold D1ψ; exact (hM1 y ej).trans_eq (by rw [hei_norm j, mul_one])
          have hm2 : |D2ψ φ δ y ej ei| ≤ M2 := by
            unfold D2ψ; exact (hM2 y ej ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one])
          have hm3 : |D3ψ φ δ y ej ej ei| ≤ M3 := by
            unfold D3ψ
            exact (hM3 y ej ej ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one, mul_one])
          have hp : |D1ψ φ δ y ej| * |D2ψ φ δ y ej ei| ≤ M1 * M2 :=
            mul_le_mul hm1 hm2 (abs_nonneg _) hM1_nn
          linarith
      _ ≤ C_G := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [C_G]
          nlinarith [show 0 ≤ M2 + M1 ^ 2 + (M4 + 2 * M2 ^ 2 + 2 * M1 * M3) by positivity]
  have hD2G_bd : ∀ i : Fin d, ∀ y, |D2G1_t φ δ y i| ≤ C_G := by
    intro i y; unfold D2G1_t
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * |∑ j : Fin d, _| ≤ (1 / 2 : ℝ) * ∑ j : Fin d,
          |D4ψ φ δ y _ _ _ _ + 2 * (D2ψ φ δ y _ _) ^ 2 + 2 * D1ψ φ δ y _ * D3ψ φ δ y _ _ _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, (M4 + 2 * M2 ^ 2 + 2 * M1 * M3) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          set ei := EuclideanSpace.basisFun (Fin d) ℝ i
          set ej := EuclideanSpace.basisFun (Fin d) ℝ j
          have t1 := abs_add_le (D4ψ φ δ y ej ej ei ei + 2 * (D2ψ φ δ y ej ei) ^ 2)
            (2 * D1ψ φ δ y ej * D3ψ φ δ y ej ei ei)
          have t2 := abs_add_le (D4ψ φ δ y ej ej ei ei) (2 * (D2ψ φ δ y ej ei) ^ 2)
          rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_sq] at t2
          rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t1
          have hm1 : |D1ψ φ δ y ej| ≤ M1 := by
            unfold D1ψ; exact (hM1 y ej).trans_eq (by rw [hei_norm j, mul_one])
          have hm2 : |D2ψ φ δ y ej ei| ≤ M2 := by
            unfold D2ψ; exact (hM2 y ej ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one])
          have hm3 : |D3ψ φ δ y ej ei ei| ≤ M3 := by
            unfold D3ψ
            exact (hM3 y ej ei ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one, mul_one])
          have hm4 : |D4ψ φ δ y ej ej ei ei| ≤ M4 := by
            unfold D4ψ
            exact (hM4 y ej ej ei ei).trans_eq
              (by rw [hei_norm j, hei_norm i, mul_one, mul_one, mul_one, mul_one])
          have hsq : D2ψ φ δ y ej ei ^ 2 ≤ M2 ^ 2 := by
            rw [← sq_abs]; gcongr
          have hp : |D1ψ φ δ y ej| * |D3ψ φ δ y ej ei ei| ≤ M1 * M3 :=
            mul_le_mul hm1 hm3 (abs_nonneg _) hM1_nn
          linarith
      _ ≤ C_G := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [C_G]
          nlinarith [show 0 ≤ M2 + M1 ^ 2 + (M3 + 2 * M1 * M2) by positivity]
  have hvt_d := hasDerivAt_t_stdGaussian hφc hK hlip hδ hGc hDGc hD2Gc hDG_sum hG_deriv hDG_deriv
    hCG hG_bd hDG_bd hD2G_bd ht x
  change HasDerivAt (fun r => vtVal φ δ r x) (vttVal φ δ t x) t at hvt_d
  have hv_pos := vVal_pos hφc hK hlip δ t x
  have hv_t := hasDerivAt_t_stdGaussian hφc hK hlip hδ
    (G := fun _ => (1 : ℝ)) (DG := fun _ _ => 0) (D2G := fun _ _ => 0)
    continuous_const (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ => by simp) (fun _ _ => hasDerivAt_const 0 (1 : ℝ))
    (fun _ _ => hasDerivAt_const 0 (0 : ℝ))
    zero_le_one (fun _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) ht x
  have hψc : Continuous (phiMoll φ δ) := continuous_of_lip hK (phiMoll_lipschitz hK hlip hlin_φ hφc δ)
  have hψlin : ∀ z, |phiMoll φ δ z| ≤ (K + |phiMoll φ δ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := phiMoll_lipschitz hK hlip hlin_φ hφc δ z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (phiMoll φ δ 0),
      abs_sub_abs_le_abs_sub (phiMoll φ δ z) (phiMoll φ δ 0)]
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    simpa only [one_mul] using integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) x
  have hint_j : ∀ j : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
        (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2) *
        Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    intro j
    refine (hint_exp.const_mul (M2 + M1 ^ 2)).mono'
      ((((hD2c _ _).comp (continuous_add_smul _ _)).add
        (((hD1c _).comp (continuous_add_smul _ _)).pow 2)).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hm1 : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ M1 := by
      unfold D1ψ
      exact (hM1 (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)).trans_eq
        (by rw [hei_norm j, mul_one])
    have hm2 : |D2ψ φ δ (x + Real.sqrt (1 - t) • w)
        (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ M2 := by
      unfold D2ψ
      exact (hM2 (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ j)).trans_eq (by rw [hei_norm j, mul_one, mul_one])
    refine (abs_add_le _ _).trans ?_
    rw [abs_sq, ← sq_abs]
    exact add_le_add hm2 (pow_le_pow_left₀ (abs_nonneg _) hm1 2)
  have h_vt_eq : -(1 / 2 : ℝ) * ∑ i : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
        (0 + 2 * 0 * D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          1 * (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2)) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _) = vtVal φ δ t x := by
    unfold vtVal G1_t
    have h_fn : (fun w : EuclideanSpace ℝ (Fin d) =>
        (-(1 / 2 : ℝ) * ∑ j : Fin d,
          (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2)) *
          Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w))) =
        fun w => -(1 / 2 : ℝ) * ∑ j : Fin d,
          (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
            (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ j) +
            (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2) *
            Real.exp (phiMoll φ δ (x + Real.sqrt (1 - t) • w)) := by
      ext w; rw [mul_assoc, Finset.sum_mul]
    rw [h_fn, integral_const_mul, integral_finsetSum _ fun j _ => hint_j j]
    congr 1; refine Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun w => by ring)
  have hv_t' : HasDerivAt (fun r : ℝ => vVal φ δ r x) (vtVal φ δ t x) t := by
    refine (hv_t.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv h_vt_eq
    dsimp only [vVal, vLam]; simp only [one_mul]
  have hd := hvt_d.div hv_t' hv_pos.ne'
  refine hd.congr_deriv ?_
  dsimp only [uttVal]
  have hv_ne := hv_pos.ne'
  field_simp [hv_ne]

lemma uVal_bounds_package {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C_g C_u2 C_u3 M_t : ℝ), 0 ≤ C_g ∧ 0 ≤ C_u2 ∧ 0 ≤ C_u3 ∧ 0 ≤ M_t ∧
      (∀ t x, ‖gradUVal φ δ t x‖ ≤ C_g) ∧
      (∀ t x h1 h2, |D2uVal φ δ t x h1 h2| ≤ C_u2 * ‖h1‖ * ‖h2‖) ∧
      (∀ t x h1 h2 h3, |D3uVal φ δ t x h1 h2 h3| ≤ C_u3 * ‖h1‖ * ‖h2‖ * ‖h3‖) ∧
      (∀ t x, |uttVal φ δ t x| ≤ M_t) := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨M1, M2, M3, M4, hM1_nn, hM2_nn, hM3_nn, hM4_nn, hM1, hM2, hM3, hM4⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : ∀ h, Continuous (fun y => D1ψ φ δ y h) := fun h =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ h)
  have hD2c : ∀ ha hb, Continuous (fun y => D2ψ φ δ y ha hb) := fun ha hb =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ ha hb)
  have hD3c : ∀ ha hb hc, Continuous (fun y => D3ψ φ δ y ha hb hc) := fun ha hb hc =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP3; fun_prop) (kerP3_bound hδ ha hb hc)
  have hD4c : ∀ ha hb hc hd, Continuous (fun y => D4ψ φ δ y ha hb hc hd) := fun ha hb hc hd =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP4 kerDP3 kerP3; fun_prop) (kerP4_bound hδ ha hb hc hd)
  have hv1_bd : ∀ t x h1, |v1Val φ δ t x h1| ≤ M1 * ‖h1‖ * vVal φ δ t x := by
    intro t x h1
    exact abs_integral_mul_exp_le ψ hψc (by positivity) hψlin (hD1c h1) (by positivity)
      (fun y => hM1 y h1) t x
  have hv2_bd : ∀ t x h1 h2, |v2Val φ δ t x h1 h2| ≤ (M2 + M1 ^ 2) * ‖h1‖ * ‖h2‖ * vVal φ δ t x := by
    intro t x h1 h2
    have hH : ∀ y, |D2ψ φ δ y h1 h2 + D1ψ φ δ y h1 * D1ψ φ δ y h2| ≤
        (M2 + M1 ^ 2) * ‖h1‖ * ‖h2‖ := by
      intro y
      have t1 := abs_add_le (D2ψ φ δ y h1 h2) (D1ψ φ δ y h1 * D1ψ φ δ y h2)
      rw [abs_mul] at t1
      have a1 : |D1ψ φ δ y h1| ≤ M1 * ‖h1‖ := hM1 y h1
      have a2 : |D1ψ φ δ y h2| ≤ M1 * ‖h2‖ := hM1 y h2
      have a12 : |D2ψ φ δ y h1 h2| ≤ M2 * ‖h1‖ * ‖h2‖ := hM2 y h1 h2
      have hp : |D1ψ φ δ y h1| * |D1ψ φ δ y h2| ≤ (M1 * ‖h1‖) * (M1 * ‖h2‖) :=
        mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      linarith
    exact abs_integral_mul_exp_le ψ hψc (by positivity) hψlin
      ((hD2c h1 h2).add ((hD1c h1).mul (hD1c h2))) (by positivity) hH t x
  have hv3_bd : ∀ t x h1 h2 h3,
      |v3Val φ δ t x h1 h2 h3| ≤ (M3 + 3 * M2 * M1 + M1 ^ 3) * ‖h1‖ * ‖h2‖ * ‖h3‖ * vVal φ δ t x := by
    intro t x h1 h2 h3
    have hH : ∀ y, |D3ψ φ δ y h1 h2 h3 + D2ψ φ δ y h1 h2 * D1ψ φ δ y h3 +
        D2ψ φ δ y h1 h3 * D1ψ φ δ y h2 + D1ψ φ δ y h1 * D2ψ φ δ y h2 h3 +
        D1ψ φ δ y h1 * D1ψ φ δ y h2 * D1ψ φ δ y h3| ≤
        (M3 + 3 * M2 * M1 + M1 ^ 3) * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
      intro y
      have a1 : |D1ψ φ δ y h1| ≤ M1 * ‖h1‖ := hM1 y h1
      have a2 : |D1ψ φ δ y h2| ≤ M1 * ‖h2‖ := hM1 y h2
      have a3 : |D1ψ φ δ y h3| ≤ M1 * ‖h3‖ := hM1 y h3
      have a12 : |D2ψ φ δ y h1 h2| ≤ M2 * ‖h1‖ * ‖h2‖ := hM2 y h1 h2
      have a13 : |D2ψ φ δ y h1 h3| ≤ M2 * ‖h1‖ * ‖h3‖ := hM2 y h1 h3
      have a23 : |D2ψ φ δ y h2 h3| ≤ M2 * ‖h2‖ * ‖h3‖ := hM2 y h2 h3
      have a123 : |D3ψ φ δ y h1 h2 h3| ≤ M3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := hM3 y h1 h2 h3
      have p1 : |D3ψ φ δ y h1 h2 h3| ≤ M3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := a123
      have p2 : |D2ψ φ δ y h1 h2 * D1ψ φ δ y h3| ≤ M2 * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
        rw [abs_mul]
        exact (mul_le_mul a12 a3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have p3 : |D2ψ φ δ y h1 h3 * D1ψ φ δ y h2| ≤ M2 * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
        rw [abs_mul]
        exact (mul_le_mul a13 a2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have p4 : |D1ψ φ δ y h1 * D2ψ φ δ y h2 h3| ≤ M2 * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
        rw [abs_mul]
        exact (mul_le_mul a1 a23 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have p5 : |D1ψ φ δ y h1 * D1ψ φ δ y h2 * D1ψ φ δ y h3| ≤ M1 ^ 3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)) a3
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t1 := abs_add_le (D3ψ φ δ y h1 h2 h3 + D2ψ φ δ y h1 h2 * D1ψ φ δ y h3 +
        D2ψ φ δ y h1 h3 * D1ψ φ δ y h2 + D1ψ φ δ y h1 * D2ψ φ δ y h2 h3)
        (D1ψ φ δ y h1 * D1ψ φ δ y h2 * D1ψ φ δ y h3)
      have t2 := abs_add_le (D3ψ φ δ y h1 h2 h3 + D2ψ φ δ y h1 h2 * D1ψ φ δ y h3 +
        D2ψ φ δ y h1 h3 * D1ψ φ δ y h2) (D1ψ φ δ y h1 * D2ψ φ δ y h2 h3)
      have t3 := abs_add_le (D3ψ φ δ y h1 h2 h3 + D2ψ φ δ y h1 h2 * D1ψ φ δ y h3)
        (D2ψ φ δ y h1 h3 * D1ψ φ δ y h2)
      have t4 := abs_add_le (D3ψ φ δ y h1 h2 h3) (D2ψ φ δ y h1 h2 * D1ψ φ δ y h3)
      linarith
    exact abs_integral_mul_exp_le ψ hψc (by positivity) hψlin
      (((((hD3c h1 h2 h3).add ((hD2c h1 h2).mul (hD1c h3))).add ((hD2c h1 h3).mul (hD1c h2))).add
        ((hD1c h1).mul (hD2c h2 h3))).add (((hD1c h1).mul (hD1c h2)).mul (hD1c h3)))
      (by positivity) hH t x
  set C_g := Real.sqrt d * M1
  set C_u2 := M2 + 2 * M1 ^ 2
  set C_u3 := M3 + 6 * M2 * M1 + 6 * M1 ^ 3
  set C_G := (1 / 2 : ℝ) * (d : ℝ) *
    ((M2 + M1 ^ 2) + (M3 + 2 * M1 * M2) + (M4 + 2 * M2 ^ 2 + 2 * M1 * M3)) + 1
  set C_vtt := (1 / 2 : ℝ) * (d : ℝ) * (C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2))
  set M_t := C_vtt + C_G ^ 2
  refine ⟨C_g, C_u2, C_u3, M_t, by positivity, by positivity, by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩
  · intro t x
    have hv_pos := vVal_pos hφc hK hlip δ t x
    have h_sq : ‖gradUVal φ δ t x‖ ^ 2 ≤ C_g ^ 2 := by
      have h_eq : ‖gradUVal φ δ t x‖ ^ 2 = ∑ i : Fin d,
          (D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        unfold gradUVal; rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        simp_rw [real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
      rw [h_eq]
      calc ∑ i : Fin d, (D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2
          ≤ ∑ _i : Fin d, M1 ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h_abs : |D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤ M1 := by
              unfold D1uVal
              rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
              have hei : ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 := OrthonormalBasis.norm_eq_one _ _
              exact (hv1_bd t x (EuclideanSpace.basisFun (Fin d) ℝ i)).trans_eq (by rw [hei, mul_one])
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i))]) h_abs
        _ = (d : ℝ) * M1 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = C_g ^ 2 := by dsimp [C_g]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact le_of_sq_le_sq h_sq (by positivity)
  · intro t x h1 h2
    have hv_pos := vVal_pos hφc hK hlip δ t x
    have d1 : |v1Val φ δ t x h1 / vVal φ δ t x| ≤ M1 * ‖h1‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv1_bd t x h1
    have d2 : |v1Val φ δ t x h2 / vVal φ δ t x| ≤ M1 * ‖h2‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv1_bd t x h2
    have d12 : |v2Val φ δ t x h1 h2 / vVal φ δ t x| ≤ (M2 + M1 ^ 2) * ‖h1‖ * ‖h2‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv2_bd t x h1 h2
    unfold D2uVal
    have t1 := abs_sub (v2Val φ δ t x h1 h2 / vVal φ δ t x)
      ((v1Val φ δ t x h1 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x))
    rw [abs_mul] at t1
    have hprod : |v1Val φ δ t x h1 / vVal φ δ t x| * |v1Val φ δ t x h2 / vVal φ δ t x| ≤
        (M1 * ‖h1‖) * (M1 * ‖h2‖) := mul_le_mul d1 d2 (abs_nonneg _) (by positivity)
    linarith [show (M2 + M1 ^ 2) * ‖h1‖ * ‖h2‖ + (M1 * ‖h1‖) * (M1 * ‖h2‖) =
      C_u2 * ‖h1‖ * ‖h2‖ by dsimp [C_u2]; ring]
  · intro t x h1 h2 h3
    have hv_pos := vVal_pos hφc hK hlip δ t x
    have r1 : |v1Val φ δ t x h1 / vVal φ δ t x| ≤ M1 * ‖h1‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv1_bd t x h1
    have r2 : |v1Val φ δ t x h2 / vVal φ δ t x| ≤ M1 * ‖h2‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv1_bd t x h2
    have r3 : |v1Val φ δ t x h3 / vVal φ δ t x| ≤ M1 * ‖h3‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv1_bd t x h3
    have r12 : |v2Val φ δ t x h1 h2 / vVal φ δ t x| ≤ (M2 + M1 ^ 2) * ‖h1‖ * ‖h2‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv2_bd t x h1 h2
    have r13 : |v2Val φ δ t x h1 h3 / vVal φ δ t x| ≤ (M2 + M1 ^ 2) * ‖h1‖ * ‖h3‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv2_bd t x h1 h3
    have r23 : |v2Val φ δ t x h2 h3 / vVal φ δ t x| ≤ (M2 + M1 ^ 2) * ‖h2‖ * ‖h3‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv2_bd t x h2 h3
    have r123 : |v3Val φ δ t x h1 h2 h3 / vVal φ δ t x| ≤
        (M3 + 3 * M2 * M1 + M1 ^ 3) * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hv3_bd t x h1 h2 h3
    have heq : D3uVal φ δ t x h1 h2 h3 =
        v3Val φ δ t x h1 h2 h3 / vVal φ δ t x -
          ((v2Val φ δ t x h1 h2 / vVal φ δ t x) * (v1Val φ δ t x h3 / vVal φ δ t x) +
            (v2Val φ δ t x h1 h3 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x) +
            (v1Val φ δ t x h1 / vVal φ δ t x) * (v2Val φ δ t x h2 h3 / vVal φ δ t x)) +
          2 * ((v1Val φ δ t x h1 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x) *
            (v1Val φ δ t x h3 / vVal φ δ t x)) := by
      unfold D3uVal; field_simp [hv_pos.ne']
    rw [heq]
    have t1 := abs_add_le (v3Val φ δ t x h1 h2 h3 / vVal φ δ t x -
      ((v2Val φ δ t x h1 h2 / vVal φ δ t x) * (v1Val φ δ t x h3 / vVal φ δ t x) +
        (v2Val φ δ t x h1 h3 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x) +
        (v1Val φ δ t x h1 / vVal φ δ t x) * (v2Val φ δ t x h2 h3 / vVal φ δ t x)))
      (2 * ((v1Val φ δ t x h1 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x) *
        (v1Val φ δ t x h3 / vVal φ δ t x)))
    have t2 := abs_sub (v3Val φ δ t x h1 h2 h3 / vVal φ δ t x)
      ((v2Val φ δ t x h1 h2 / vVal φ δ t x) * (v1Val φ δ t x h3 / vVal φ δ t x) +
        (v2Val φ δ t x h1 h3 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x) +
        (v1Val φ δ t x h1 / vVal φ δ t x) * (v2Val φ δ t x h2 h3 / vVal φ δ t x))
    have t3 := abs_add_le ((v2Val φ δ t x h1 h2 / vVal φ δ t x) * (v1Val φ δ t x h3 / vVal φ δ t x) +
      (v2Val φ δ t x h1 h3 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x))
      ((v1Val φ δ t x h1 / vVal φ δ t x) * (v2Val φ δ t x h2 h3 / vVal φ δ t x))
    have t4 := abs_add_le ((v2Val φ δ t x h1 h2 / vVal φ δ t x) * (v1Val φ δ t x h3 / vVal φ δ t x))
      ((v2Val φ δ t x h1 h3 / vVal φ δ t x) * (v1Val φ δ t x h2 / vVal φ δ t x))
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t1
    rw [abs_mul] at t3
    rw [abs_mul, abs_mul] at t4
    have p1 : |v2Val φ δ t x h1 h2 / vVal φ δ t x| * |v1Val φ δ t x h3 / vVal φ δ t x| ≤
        (M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
      calc _ ≤ ((M2 + M1 ^ 2) * ‖h1‖ * ‖h2‖) * (M1 * ‖h3‖) :=
          mul_le_mul r12 r3 (abs_nonneg _) (by positivity)
        _ = (M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by ring
    have p2 : |v2Val φ δ t x h1 h3 / vVal φ δ t x| * |v1Val φ δ t x h2 / vVal φ δ t x| ≤
        (M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
      calc _ ≤ ((M2 + M1 ^ 2) * ‖h1‖ * ‖h3‖) * (M1 * ‖h2‖) :=
          mul_le_mul r13 r2 (abs_nonneg _) (by positivity)
        _ = (M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by ring
    have p3 : |v1Val φ δ t x h1 / vVal φ δ t x| * |v2Val φ δ t x h2 h3 / vVal φ δ t x| ≤
        (M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
      calc _ ≤ (M1 * ‖h1‖) * ((M2 + M1 ^ 2) * ‖h2‖ * ‖h3‖) :=
          mul_le_mul r1 r23 (abs_nonneg _) (by positivity)
        _ = (M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by ring
    have p4 : 2 * (|v1Val φ δ t x h1 / vVal φ δ t x| * |v1Val φ δ t x h2 / vVal φ δ t x| *
        |v1Val φ δ t x h3 / vVal φ δ t x|) ≤ 2 * M1 ^ 3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by
      calc _ ≤ 2 * ((M1 * ‖h1‖) * (M1 * ‖h2‖) * (M1 * ‖h3‖)) := by gcongr
        _ = 2 * M1 ^ 3 * ‖h1‖ * ‖h2‖ * ‖h3‖ := by ring
    linarith [show (M3 + 3 * M2 * M1 + M1 ^ 3) * ‖h1‖ * ‖h2‖ * ‖h3‖ +
      3 * ((M2 + M1 ^ 2) * M1 * ‖h1‖ * ‖h2‖ * ‖h3‖) +
      2 * M1 ^ 3 * ‖h1‖ * ‖h2‖ * ‖h3‖ = C_u3 * ‖h1‖ * ‖h2‖ * ‖h3‖ by dsimp [C_u3]; ring]
  · intro t x
    have hv_pos := vVal_pos hφc hK hlip δ t x
    have hCG : 0 ≤ C_G := by positivity
    have hei_norm : ∀ i : Fin d, ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 :=
      fun i => OrthonormalBasis.norm_eq_one _ _
    have hGc : Continuous (G1_t φ δ) := by
      unfold G1_t
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
        (hD2c _ _).add ((hD1c _).pow 2))
    have hDGc : ∀ i : Fin d, Continuous (fun y => DG1_t φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) := by
      intro i; unfold DG1_t
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
        (hD3c _ _ _).add ((continuous_const.mul (hD1c _)).mul (hD2c _ _)))
    have hD2Gc : ∀ i : Fin d, Continuous (fun y => D2G1_t φ δ y i) := by
      intro i; unfold D2G1_t
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
        ((hD4c _ _ _ _).add (continuous_const.mul ((hD2c _ _).pow 2))).add
          ((continuous_const.mul (hD1c _)).mul (hD3c _ _ _)))
    have hG_bd : ∀ y, |G1_t φ δ y| ≤ C_G := by
      intro y; unfold G1_t
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |∑ j : Fin d, _| ≤ (1 / 2 : ℝ) * ∑ j : Fin d, |D2ψ φ δ y _ _ + (D1ψ φ δ y _) ^ 2| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, (M2 + M1 ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
            set ej := EuclideanSpace.basisFun (Fin d) ℝ j
            have hm1 : |D1ψ φ δ y ej| ≤ M1 := by
              unfold D1ψ; exact (hM1 y ej).trans_eq (by rw [hei_norm j, mul_one])
            have hm2 : |D2ψ φ δ y ej ej| ≤ M2 := by
              unfold D2ψ; exact (hM2 y ej ej).trans_eq (by rw [hei_norm j, mul_one, mul_one])
            refine (abs_add_le (D2ψ φ δ y ej ej) ((D1ψ φ δ y ej) ^ 2)).trans ?_
            rw [abs_sq, ← sq_abs]
            exact add_le_add hm2 (pow_le_pow_left₀ (abs_nonneg _) hm1 2)
        _ ≤ C_G := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_G]
            nlinarith [show 0 ≤ M3 + 2 * M1 * M2 + (M4 + 2 * M2 ^ 2 + 2 * M1 * M3) by positivity]
    have hDG_bd : ∀ i : Fin d, ∀ y, |DG1_t φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤ C_G := by
      intro i y; unfold DG1_t
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |∑ j : Fin d, _| ≤ (1 / 2 : ℝ) * ∑ j : Fin d,
            |D3ψ φ δ y _ _ _ + 2 * D1ψ φ δ y _ * D2ψ φ δ y _ _| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, (M3 + 2 * M1 * M2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
            set ei := EuclideanSpace.basisFun (Fin d) ℝ i
            set ej := EuclideanSpace.basisFun (Fin d) ℝ j
            have t1 := abs_add_le (D3ψ φ δ y ej ej ei) (2 * D1ψ φ δ y ej * D2ψ φ δ y ej ei)
            rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t1
            have hm1 : |D1ψ φ δ y ej| ≤ M1 := by
              unfold D1ψ; exact (hM1 y ej).trans_eq (by rw [hei_norm j, mul_one])
            have hm2 : |D2ψ φ δ y ej ei| ≤ M2 := by
              unfold D2ψ
              exact (hM2 y ej ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one])
            have hm3 : |D3ψ φ δ y ej ej ei| ≤ M3 := by
              unfold D3ψ
              exact (hM3 y ej ej ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one, mul_one])
            have hp : |D1ψ φ δ y ej| * |D2ψ φ δ y ej ei| ≤ M1 * M2 :=
              mul_le_mul hm1 hm2 (abs_nonneg _) hM1_nn
            linarith
        _ ≤ C_G := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_G]
            nlinarith [show 0 ≤ M2 + M1 ^ 2 + (M4 + 2 * M2 ^ 2 + 2 * M1 * M3) by positivity]
    have hD2G_bd : ∀ i : Fin d, ∀ y, |D2G1_t φ δ y i| ≤ C_G := by
      intro i y; unfold D2G1_t
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |∑ j : Fin d, _| ≤ (1 / 2 : ℝ) * ∑ j : Fin d,
            |D4ψ φ δ y _ _ _ _ + 2 * (D2ψ φ δ y _ _) ^ 2 + 2 * D1ψ φ δ y _ * D3ψ φ δ y _ _ _| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin d, (M4 + 2 * M2 ^ 2 + 2 * M1 * M3) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
            set ei := EuclideanSpace.basisFun (Fin d) ℝ i
            set ej := EuclideanSpace.basisFun (Fin d) ℝ j
            have t1 := abs_add_le (D4ψ φ δ y ej ej ei ei + 2 * (D2ψ φ δ y ej ei) ^ 2)
              (2 * D1ψ φ δ y ej * D3ψ φ δ y ej ei ei)
            have t2 := abs_add_le (D4ψ φ δ y ej ej ei ei) (2 * (D2ψ φ δ y ej ei) ^ 2)
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_sq] at t2
            rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t1
            have hm1 : |D1ψ φ δ y ej| ≤ M1 := by
              unfold D1ψ; exact (hM1 y ej).trans_eq (by rw [hei_norm j, mul_one])
            have hm2 : |D2ψ φ δ y ej ei| ≤ M2 := by
              unfold D2ψ
              exact (hM2 y ej ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one])
            have hm3 : |D3ψ φ δ y ej ei ei| ≤ M3 := by
              unfold D3ψ
              exact (hM3 y ej ei ei).trans_eq (by rw [hei_norm j, hei_norm i, mul_one, mul_one, mul_one])
            have hm4 : |D4ψ φ δ y ej ej ei ei| ≤ M4 := by
              unfold D4ψ
              exact (hM4 y ej ej ei ei).trans_eq
                (by rw [hei_norm j, hei_norm i, mul_one, mul_one, mul_one, mul_one])
            have hsq : D2ψ φ δ y ej ei ^ 2 ≤ M2 ^ 2 := by
              rw [← sq_abs]; gcongr
            have hp : |D1ψ φ δ y ej| * |D3ψ φ δ y ej ei ei| ≤ M1 * M3 :=
              mul_le_mul hm1 hm3 (abs_nonneg _) hM1_nn
            linarith
        _ ≤ C_G := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_G]
            nlinarith [show 0 ≤ M2 + M1 ^ 2 + (M3 + 2 * M1 * M2) by positivity]
    have hvt_bd : |vtVal φ δ t x| ≤ C_G * vVal φ δ t x :=
      abs_integral_mul_exp_le ψ hψc (by positivity) hψlin hGc (by positivity) hG_bd t x
    have hvtt_bd : |vttVal φ δ t x| ≤ C_vtt * vVal φ δ t x := by
      unfold vttVal
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      have h_each : ∀ i : Fin d, |∫ w, (D2G1_t φ δ (x + Real.sqrt (1 - t) • w) i +
          2 * DG1_t φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) *
            D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          G1_t φ δ (x + Real.sqrt (1 - t) • w) *
            (D2ψ φ δ (x + Real.sqrt (1 - t) • w)
              (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
              (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i)) ^ 2)) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w)) ∂(stdGaussian _)| ≤
          (C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2)) * vVal φ δ t x := by
        intro i
        set ei := EuclideanSpace.basisFun (Fin d) ℝ i
        refine abs_integral_mul_exp_le ψ hψc (by positivity) hψlin
          (((hD2Gc i).add ((continuous_const.mul (hDGc i)).mul (hD1c ei))).add
            (hGc.mul ((hD2c ei ei).add ((hD1c ei).pow 2))))
          (by positivity) (fun y => ?_) t x
        change |D2G1_t φ δ y i + 2 * DG1_t φ δ y ei * D1ψ φ δ y ei +
          G1_t φ δ y * (D2ψ φ δ y ei ei + (D1ψ φ δ y ei) ^ 2)| ≤
          C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2)
        have t1 := abs_add_le (D2G1_t φ δ y i + 2 * DG1_t φ δ y ei * D1ψ φ δ y ei)
          (G1_t φ δ y * (D2ψ φ δ y ei ei + (D1ψ φ δ y ei) ^ 2))
        have t2 := abs_add_le (D2G1_t φ δ y i) (2 * DG1_t φ δ y ei * D1ψ φ δ y ei)
        have t3 := abs_add_le (D2ψ φ δ y ei ei) ((D1ψ φ δ y ei) ^ 2)
        rw [abs_mul] at t1
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at t2
        rw [abs_sq] at t3
        have hm1 : |D1ψ φ δ y ei| ≤ M1 := by
          unfold D1ψ; exact (hM1 y ei).trans_eq (by rw [hei_norm i, mul_one])
        have hm2 : |D2ψ φ δ y ei ei| ≤ M2 := by
          unfold D2ψ; exact (hM2 y ei ei).trans_eq (by rw [hei_norm i, mul_one, mul_one])
        have hd2g := hD2G_bd i y
        have hdg := hDG_bd i y
        have hg := hG_bd y
        have hsq : D1ψ φ δ y ei ^ 2 ≤ M1 ^ 2 := by
          rw [← sq_abs]; gcongr
        have hp1 : |DG1_t φ δ y ei| * |D1ψ φ δ y ei| ≤ C_G * M1 :=
          mul_le_mul hdg hm1 (abs_nonneg _) hCG
        have hp2 : |G1_t φ δ y| * |D2ψ φ δ y ei ei + (D1ψ φ δ y ei) ^ 2| ≤ C_G * (M2 + M1 ^ 2) :=
          mul_le_mul hg (by linarith) (abs_nonneg _) hCG
        linarith
      calc (1 / 2 : ℝ) * |∑ i : Fin d, _|
          ≤ (1 / 2 : ℝ) * ∑ i : Fin d, |∫ w, _ ∂(stdGaussian _)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin d,
              ((C_G + 2 * C_G * M1 + C_G * (M2 + M1 ^ 2)) * vVal φ δ t x) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h_each i) (by norm_num)
        _ = C_vtt * vVal φ δ t x := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_vtt]; ring
    have q1 : |vtVal φ δ t x / vVal φ δ t x| ≤ C_G := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hvt_bd
    have q2 : |vttVal φ δ t x / vVal φ δ t x| ≤ C_vtt := by
      rw [abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]; exact hvtt_bd
    unfold uttVal
    have t1 := abs_sub (vttVal φ δ t x / vVal φ δ t x) ((vtVal φ δ t x / vVal φ δ t x) ^ 2)
    rw [abs_sq] at t1
    have hsq : (vtVal φ δ t x / vVal φ δ t x) ^ 2 ≤ C_G ^ 2 := by
      rw [← sq_abs]; gcongr
    linarith

lemma gradUVal_continuous_x {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Continuous (gradUVal φ δ t) := by
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  obtain ⟨M1, _, _, _, hM1_nn, _, _, _, hM1, _, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hv_c : Continuous (fun x => vVal φ δ t x) := by
    simpa [vVal, vLam] using continuous_exp_integral_x hφc hK hlip hδ
      (H := fun _ => (1 : ℝ)) continuous_const zero_le_one (fun _ => by norm_num) t
  unfold gradUVal
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  have hD1c : Continuous (fun y => D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ _)
  have hei : ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have hv1_c : Continuous (fun x => v1Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    continuous_exp_integral_x hφc hK hlip hδ hD1c (B := M1) hM1_nn
      (fun y => by unfold D1ψ; exact (hM1 y _).trans_eq (by rw [hei, mul_one])) t
  have hd1u_c : Continuous (fun x => D1uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    hv1_c.div hv_c fun x => (vVal_pos hφc hK hlip δ t x).ne'
  exact hd1u_c.smul continuous_const

lemma D1uVal_eq_inner_grad {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    D1uVal φ δ t x h = ⟪gradUVal φ δ t x, h⟫ := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨M1, _, _, _, hM1_nn, _, _, _, hM1, _, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    simpa only [one_mul] using integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) x
  have hD1c : ∀ i : Fin d, Continuous (fun y => D1ψ φ δ y (EuclideanSpace.basisFun (Fin d) ℝ i)) :=
    fun i => gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ _)
  have hint_i : ∀ i : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      h.ofLp i * (D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w)))) (stdGaussian _) := by
    intro i
    have hei : ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    refine ((hint_exp.const_mul M1).mono'
      (((hD1c i).comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable
      (ae_of_all _ fun w => by
        change ‖D1ψ φ δ (x + Real.sqrt (1 - t) • w) (EuclideanSpace.basisFun (Fin d) ℝ i) *
          Real.exp (ψ (x + Real.sqrt (1 - t) • w))‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        unfold D1ψ
        exact (hM1 _ _).trans_eq (by rw [hei, mul_one]))).const_mul _
  have hv1_eq : v1Val φ δ t x h = ∑ i : Fin d,
      h.ofLp i * v1Val φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    unfold v1Val
    have h_fn : (fun w : EuclideanSpace ℝ (Fin d) =>
        D1ψ φ δ (x + Real.sqrt (1 - t) • w) h * Real.exp (ψ (x + Real.sqrt (1 - t) • w))) =
        fun w => ∑ i : Fin d, h.ofLp i * (D1ψ φ δ (x + Real.sqrt (1 - t) • w)
          (EuclideanSpace.basisFun (Fin d) ℝ i) * Real.exp (ψ (x + Real.sqrt (1 - t) • w))) := by
      ext w
      rw [D1ψ_sum_basis hφc.measurable hlin_φ hδ _ h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h_fn, integral_finsetSum _ fun i _ => hint_i i]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  unfold D1uVal
  rw [hv1_eq, Finset.sum_div]
  unfold gradUVal
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← sum_basisFun_eq h]
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  unfold D1uVal; ring

lemma D2uVal_bilinear {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ h1 h1' h2, D2uVal φ δ t x (h1 + h1') h2 = D2uVal φ δ t x h1 h2 + D2uVal φ δ t x h1' h2) ∧
    (∀ c h1 h2, D2uVal φ δ t x (c • h1) h2 = c * D2uVal φ δ t x h1 h2) ∧
    (∀ h1 h2, D2uVal φ δ t x h1 h2 = D2uVal φ δ t x h2 h1) := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨M1, M2, _, _, hM1_nn, hM2_nn, _, _, hM1, hM2, _, _⟩ :=
    gaussConv_bounds_package hφc (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ
  have hD1c : ∀ h, Continuous (fun y => D1ψ φ δ y h) := fun h =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP1; fun_prop) (kerP1_bound hδ h)
  have hD2c : ∀ ha hb, Continuous (fun y => D2ψ φ δ y ha hb) := fun ha hb =>
    gaussConv_continuous hφc.measurable (by positivity)
      (fun a b => (hlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg (φ 0))))
      hlin_φ hδ (by unfold kerP2; fun_prop) (kerP2_bound hδ ha hb)
  have hint_exp : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      Real.exp (ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    simpa only [one_mul] using integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
      (Real.sqrt (1 - t)) x
  have hint_v1 : ∀ h, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      D1ψ φ δ (x + Real.sqrt (1 - t) • w) h * Real.exp (ψ (x + Real.sqrt (1 - t) • w)))
      (stdGaussian _) := by
    intro h
    refine (hint_exp.const_mul (M1 * ‖h‖)).mono'
      (((hD1c h).comp (continuous_add_smul _ _)).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hM1 _ h) (Real.exp_pos _).le
  have hint_v2 : ∀ ha hb, Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      (D2ψ φ δ (x + Real.sqrt (1 - t) • w) ha hb +
        D1ψ φ δ (x + Real.sqrt (1 - t) • w) ha * D1ψ φ δ (x + Real.sqrt (1 - t) • w) hb) *
        Real.exp (ψ (x + Real.sqrt (1 - t) • w))) (stdGaussian _) := by
    intro ha hb
    refine (hint_exp.const_mul ((M2 + M1 ^ 2) * ‖ha‖ * ‖hb‖)).mono'
      ((((hD2c ha hb).comp (continuous_add_smul _ _)).add
        (((hD1c ha).comp (continuous_add_smul _ _)).mul
        ((hD1c hb).comp (continuous_add_smul _ _)))).mul
        (Real.continuous_exp.comp
          (hψc.comp (continuous_add_smul _ _)))).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have t1 := abs_add_le (D2ψ φ δ (x + Real.sqrt (1 - t) • w) ha hb)
      (D1ψ φ δ (x + Real.sqrt (1 - t) • w) ha * D1ψ φ δ (x + Real.sqrt (1 - t) • w) hb)
    rw [abs_mul] at t1
    have a1 : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) ha| ≤ M1 * ‖ha‖ := hM1 _ ha
    have a2 : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) hb| ≤ M1 * ‖hb‖ := hM1 _ hb
    have a12 : |D2ψ φ δ (x + Real.sqrt (1 - t) • w) ha hb| ≤ M2 * ‖ha‖ * ‖hb‖ := hM2 _ ha hb
    have hp : |D1ψ φ δ (x + Real.sqrt (1 - t) • w) ha| *
        |D1ψ φ δ (x + Real.sqrt (1 - t) • w) hb| ≤ (M1 * ‖ha‖) * (M1 * ‖hb‖) :=
      mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h1' h2
    have hv1 : v1Val φ δ t x (h1 + h1') = v1Val φ δ t x h1 + v1Val φ δ t x h1' := by
      unfold v1Val
      rw [← integral_add (hint_v1 h1) (hint_v1 h1')]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only; rw [D1ψ_add hφc.measurable hlin_φ hδ]; ring
    have hv2 : v2Val φ δ t x (h1 + h1') h2 = v2Val φ δ t x h1 h2 + v2Val φ δ t x h1' h2 := by
      unfold v2Val
      rw [← integral_add (hint_v2 h1 h2) (hint_v2 h1' h2)]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only; rw [D2ψ_add_left hφc.measurable hlin_φ hδ, D1ψ_add hφc.measurable hlin_φ hδ]; ring
    unfold D2uVal; rw [hv1, hv2]; ring
  · intro c h1 h2
    have hv1 : v1Val φ δ t x (c • h1) = c * v1Val φ δ t x h1 := by
      unfold v1Val
      rw [← integral_const_mul c]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only; rw [D1ψ_smul hφc.measurable hlin_φ hδ]; ring
    have hv2 : v2Val φ δ t x (c • h1) h2 = c * v2Val φ δ t x h1 h2 := by
      unfold v2Val
      rw [← integral_const_mul c]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only; rw [D2ψ_smul_left hφc.measurable hlin_φ hδ, D1ψ_smul hφc.measurable hlin_φ hδ]; ring
    unfold D2uVal; rw [hv1, hv2]; ring
  · intro h1 h2
    have hv2 : v2Val φ δ t x h1 h2 = v2Val φ δ t x h2 h1 := by
      unfold v2Val
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only; rw [D2ψ_comm, mul_comm (D1ψ φ δ _ h1) (D1ψ φ δ _ h2)]
    unfold D2uVal; rw [hv2]; ring

lemma integral_D2uVal_stdGaussian {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    (∫ z : EuclideanSpace ℝ (Fin d), D2uVal φ δ t x z z ∂(stdGaussian _) =
      ∑ i : Fin d, D2uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i)) ∧
    (∫ z : EuclideanSpace ℝ (Fin d), D2uVal φ δ t x z v ∂(stdGaussian _) = 0) ∧
    (∫ z : EuclideanSpace ℝ (Fin d), D2uVal φ δ t x v z ∂(stdGaussian _) = 0) := by
  obtain ⟨haddL, hsmulL, hcomm⟩ := D2uVal_bilinear hφc hK hlip hδ t x
  have haddR : ∀ h1 h2 h2', D2uVal φ δ t x h1 (h2 + h2') =
      D2uVal φ δ t x h1 h2 + D2uVal φ δ t x h1 h2' := by
    intro h1 h2 h2'; rw [hcomm, haddL, hcomm h2 h1, hcomm h2' h1]
  have hsmulR : ∀ c h1 h2, D2uVal φ δ t x h1 (c • h2) = c * D2uVal φ δ t x h1 h2 := by
    intro c h1 h2; rw [hcomm, hsmulL, hcomm h2 h1]
  have hlinL : ∀ h1 h2, D2uVal φ δ t x h1 h2 =
      ∑ i : Fin d, h1.ofLp i * D2uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) h2 := by
    intro h1 h2
    conv_lhs => rw [← sum_basisFun_eq h1]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        simpa using hsmulL 0 0 h2
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, haddL, hsmulL, ih]
  have hlinR : ∀ h1 h2, D2uVal φ δ t x h1 h2 =
      ∑ j : Fin d, h2.ofLp j * D2uVal φ δ t x h1 (EuclideanSpace.basisFun (Fin d) ℝ j) := by
    intro h1 h2; rw [hcomm, hlinL]; refine Finset.sum_congr rfl fun j _ => by rw [hcomm]
  have hint_coord : ∀ i : Fin d, Integrable (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i)
      (stdGaussian _) := fun i =>
    (IsGaussian.memLp_dual (stdGaussian _) (EuclideanSpace.proj i) 1 (by norm_num)).integrable le_rfl
  have hmean0 : ∀ i : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), z.ofLp i ∂(stdGaussian _) = 0 := fun i => by
    simpa [EuclideanSpace.proj] using
      integral_strongDual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (EuclideanSpace.proj i)
  have hint_ij : ∀ i j : Fin d, Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      z.ofLp i * z.ofLp j) (stdGaussian _) := by
    intro i j
    have hmi := (IsGaussian.memLp_dual (stdGaussian _) (EuclideanSpace.proj i) 2 (by norm_num))
    have hmj := (IsGaussian.memLp_dual (stdGaussian _) (EuclideanSpace.proj j) 2 (by norm_num))
    exact hmi.integrable_mul hmj
  refine ⟨?_, ?_, ?_⟩
  · have h_exp : (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t x z z) = fun z =>
        ∑ i : Fin d, ∑ j : Fin d, (z.ofLp i * z.ofLp j) *
          D2uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i)
            (EuclideanSpace.basisFun (Fin d) ℝ j) := by
      ext z
      rw [hlinL z z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlinR _ z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h_exp, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hint_ij i j).mul_const _]
      simp_rw [integral_mul_const, integral_eval_mul_stdGaussian]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · intro i _
      exact integrable_finsetSum _ fun j _ => (hint_ij i j).mul_const _
  · have h_exp : (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t x z v) = fun z =>
        ∑ i : Fin d, z.ofLp i * D2uVal φ δ t x (EuclideanSpace.basisFun (Fin d) ℝ i) v := by
      ext z; exact hlinL z v
    rw [h_exp, integral_finsetSum _ fun i _ => (hint_coord i).mul_const _]
    simp_rw [integral_mul_const, hmean0, zero_mul, Finset.sum_const_zero]
  · have h_exp : (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t x v z) = fun z =>
        ∑ j : Fin d, z.ofLp j * D2uVal φ δ t x v (EuclideanSpace.basisFun (Fin d) ℝ j) := by
      ext z; exact hlinR v z
    rw [h_exp, integral_finsetSum _ fun j _ => (hint_coord j).mul_const _]
    simp_rw [integral_mul_const, hmean0, zero_mul, Finset.sum_const_zero]

lemma one_step_err_bound {d N : ℕ} (hN : 1 < N) {C_u3 C_g : ℝ}
    (hCu3 : 0 ≤ C_u3) (hCg : 0 ≤ C_g) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ C_g) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3) (stdGaussian _) ∧
      ∫ z : EuclideanSpace ℝ (Fin d),
          C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3 ∂(stdGaussian _) ≤
        4 * C_u3 * ((∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 3 ∂(stdGaussian _)) + C_g ^ 3) /
          ((N : ℝ) * Real.sqrt N) := by
  have hint_n3 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 3) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 3 0
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by norm_cast; omega
  have hsN_ge1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  have hsN_le_N : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq hN_pos.le
  have h_pt : ∀ z : EuclideanSpace ℝ (Fin d),
      C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3 ≤
        4 * C_u3 / ((N : ℝ) * Real.sqrt N) * ‖z‖ ^ 3 + 4 * C_u3 * C_g ^ 3 / (N : ℝ) ^ 3 := by
    intro z
    have h_ab : ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ≤
        (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g := by
      calc ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖
          ≤ ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v‖ := norm_add_le _ _
        _ ≤ (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]; gcongr
    have h_cub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
      intro a b ha hb
      nlinarith [sq_nonneg (a - b), mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]
    have hc1 := h_cub ((1 / Real.sqrt N) * ‖z‖) ((1 / (N : ℝ)) * C_g) (by positivity) (by positivity)
    have hpow : (1 / Real.sqrt N) ^ 3 = 1 / ((N : ℝ) * Real.sqrt N) := by
      rw [one_div, inv_pow, ← one_div, show Real.sqrt N ^ 3 = Real.sqrt N ^ 2 * Real.sqrt N by ring,
        Real.sq_sqrt hN_pos.le, mul_comm]
    calc C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3
        ≤ C_u3 * ((1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g) ^ 3 := by gcongr
      _ ≤ C_u3 * (4 * (((1 / Real.sqrt N) * ‖z‖) ^ 3 + ((1 / (N : ℝ)) * C_g) ^ 3)) := by gcongr
      _ = 4 * C_u3 / ((N : ℝ) * Real.sqrt N) * ‖z‖ ^ 3 + 4 * C_u3 * C_g ^ 3 / (N : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, hpow]; ring
  have hint_err : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3) (stdGaussian _) := by
    refine ((hint_n3.const_mul (4 * C_u3 / ((N : ℝ) * Real.sqrt N))).add
      (integrable_const (4 * C_u3 * C_g ^ 3 / (N : ℝ) ^ 3))).mono'
      (((((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z)).const_smul
        (1 / Real.sqrt N)).add continuous_const).norm.pow 3).const_mul C_u3).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact h_pt z)
  refine ⟨hint_err, ?_⟩
  have h_ub : ∫ z : EuclideanSpace ℝ (Fin d),
        C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3 ∂(stdGaussian _) ≤
      ∫ z : EuclideanSpace ℝ (Fin d), (4 * C_u3 / ((N : ℝ) * Real.sqrt N) * ‖z‖ ^ 3 +
        4 * C_u3 * C_g ^ 3 / (N : ℝ) ^ 3) ∂(stdGaussian _) :=
    integral_mono hint_err ((hint_n3.const_mul _).add (integrable_const _)) h_pt
  rw [integral_add (hint_n3.const_mul _) (integrable_const _),
    integral_const_mul (4 * C_u3 / ((N : ℝ) * Real.sqrt N)),
    integral_const] at h_ub
  simp only [probReal_univ, smul_eq_mul, one_mul] at h_ub
  have hN3_le : ((N : ℝ) * Real.sqrt N) ≤ (N : ℝ) ^ 3 := by
    have : (N : ℝ) * Real.sqrt N ≤ (N : ℝ) * (N : ℝ) := by gcongr
    nlinarith
  have h_div : 4 * C_u3 * C_g ^ 3 / (N : ℝ) ^ 3 ≤
      4 * C_u3 * C_g ^ 3 / ((N : ℝ) * Real.sqrt N) := by
    gcongr
  calc ∫ z, C_u3 * ‖(1 / Real.sqrt N) • z + (1 / N : ℝ) • v‖ ^ 3 ∂(stdGaussian _)
      ≤ 4 * C_u3 / ((N : ℝ) * Real.sqrt N) * (∫ z, ‖z‖ ^ 3 ∂(stdGaussian _)) +
          4 * C_u3 * C_g ^ 3 / (N : ℝ) ^ 3 := h_ub
    _ ≤ 4 * C_u3 / ((N : ℝ) * Real.sqrt N) * (∫ z, ‖z‖ ^ 3 ∂(stdGaussian _)) +
          4 * C_u3 * C_g ^ 3 / ((N : ℝ) * Real.sqrt N) := add_le_add le_rfl h_div
    _ = 4 * C_u3 * ((∫ z, ‖z‖ ^ 3 ∂(stdGaussian _)) + C_g ^ 3) / ((N : ℝ) * Real.sqrt N) := by ring

lemma one_step_u_lower_bound {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_step : ℝ, 0 ≤ C_step ∧ ∀ (N : ℕ), 1 < N → ∀ k : ℕ, k + 1 < N →
      ∀ x : EuclideanSpace ℝ (Fin d),
        uVal φ δ ((k : ℝ) / N) x - C_step / ((N : ℝ) * Real.sqrt N) ≤
          (∫ z : EuclideanSpace ℝ (Fin d),
            uVal φ δ (((k + 1 : ℕ) : ℝ) / N)
              (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) •
                gradUVal φ δ (((k + 1 : ℕ) : ℝ) / N) x) ∂(stdGaussian _)) -
            (1 / (2 * N : ℝ)) * ‖gradUVal φ δ (((k + 1 : ℕ) : ℝ) / N) x‖ ^ 2 := by
  obtain ⟨C_g, C_u2, C_u3, M_t, hCg, hCu2, hCu3, hMt, hg_bd, h2_bd, h3_bd, ht_bd⟩ :=
    uVal_bounds_package hφc hK hlip hδ
  have hint_n3 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 3) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 3 0
  set E3 := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 3 ∂(stdGaussian _)
  have hE3 : 0 ≤ E3 := integral_nonneg fun z => pow_nonneg (norm_nonneg z) 3
  set C_step : ℝ := M_t + (1 / 2 : ℝ) * C_u2 * C_g ^ 2 + 4 * C_u3 * (E3 + C_g ^ 3)
  refine ⟨C_step, by positivity, fun N hN k hk x => ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := by norm_cast; omega
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsN_ge1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN_ge1
  have hsN_le_N : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq hN_pos.le
  set t0 : ℝ := (k : ℝ) / N
  set t1 : ℝ := ((k + 1 : ℕ) : ℝ) / N
  have ht01 : t0 ≤ t1 := by dsimp [t0, t1]; gcongr; norm_cast; omega
  have ht1 : t1 < 1 := by dsimp [t1]; rw [div_lt_one hN_pos]; norm_cast
  have ht_diff : t1 - t0 = 1 / N := by
    dsimp [t0, t1]; push_cast; ring
  have hmvt_t : |uVal φ δ t1 x - uVal φ δ t0 x - (1 / N : ℝ) * utVal φ δ t1 x| ≤
      M_t * (1 / N : ℝ) ^ 2 := by
    have h1 := mvt_order1_step (f := fun r => uVal φ δ r x) (f' := fun r => utVal φ δ r x)
      (f'' := fun r => uttVal φ δ r x) ht01 hMt
      (fun r hr => hasDerivAt_uVal_t hφc hK hlip hδ (lt_of_le_of_lt hr.2 ht1) x)
      (fun r hr => hasDerivAt_utVal_t hφc hK hlip hδ (lt_of_le_of_lt hr.2 ht1) x)
      (fun r _ => ht_bd r x)
    rwa [ht_diff] at h1
  set v := gradUVal φ δ t1 x
  have hv_bd : ‖v‖ ≤ C_g := hg_bd t1 x
  let Δx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => (1 / Real.sqrt N) • z + (1 / N : ℝ) • v
  have h_tay : ∀ z : EuclideanSpace ℝ (Fin d),
      |uVal φ δ t1 (x + Δx z) - uVal φ δ t1 x - D1uVal φ δ t1 x (Δx z) -
        (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)| ≤ C_u3 * ‖Δx z‖ ^ 3 := by
    intro z
    have h1 := taylor_order2_01 (g := fun s => uVal φ δ t1 (x + s • Δx z))
      (g' := fun s => D1uVal φ δ t1 (x + s • Δx z) (Δx z))
      (g'' := fun s => D2uVal φ δ t1 (x + s • Δx z) (Δx z) (Δx z))
      (g''' := fun s => D3uVal φ δ t1 (x + s • Δx z) (Δx z) (Δx z) (Δx z))
      (M := C_u3 * ‖Δx z‖ ^ 3) (by positivity)
      (fun s _ => hasDerivAt_uVal_x hφc hK hlip hδ t1 x (Δx z) s)
      (fun s _ => hasDerivAt_D1uVal_x hφc hK hlip hδ t1 x (Δx z) (Δx z) s)
      (fun s _ => hasDerivAt_D2uVal_x hφc hK hlip hδ t1 x (Δx z) (Δx z) (Δx z) s)
      (fun s _ => (h3_bd t1 (x + s • Δx z) (Δx z) (Δx z) (Δx z)).trans_eq (by ring))
    simpa only [one_smul, zero_smul, add_zero] using h1
  have hint_n1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
  have hint_n2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 2 0
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous (phiMoll φ δ) := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |phiMoll φ δ z| ≤ (K + |phiMoll φ δ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (phiMoll φ δ 0),
      abs_sub_abs_le_abs_sub (phiMoll φ δ z) (phiMoll φ δ 0)]
  obtain ⟨C_u, hCu, h_ugrowth⟩ := uLam_linear_growth hψc (by positivity)
    (fun a b => (hψlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)))
    hψlin zero_lt_one
  have ht1_Icc : t1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t1]; positivity, ht1.le⟩
  have hu_cont : Continuous (uVal φ δ t1) :=
    continuous_of_lip (by positivity)
      (uLam_lipschitz hψc (by positivity)
        (fun a b => (hψlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)))
        hψlin zero_lt_one t1)
  have hint_u : Integrable (fun z : EuclideanSpace ℝ (Fin d) => uVal φ δ t1 (x + Δx z))
      (stdGaussian _) := by
    refine ((hint_n1.const_mul (C_u * (1 / Real.sqrt N))).add
      (integrable_const (C_u * (1 + ‖x‖ + (1 / (N : ℝ)) * C_g)))).mono'
      (hu_cont.comp (continuous_const.add
        (((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin d) => z)).const_smul
          (1 / Real.sqrt N)).add continuous_const))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have hn : ‖x + Δx z‖ ≤ ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g := by
      calc ‖x + Δx z‖ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v‖ := by
            calc ‖x + ((1 / Real.sqrt N) • z + (1 / N : ℝ) • v)‖
                ≤ ‖x + (1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v‖ := by
                  rw [← add_assoc]; exact norm_add_le _ _
              _ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v‖ := by
                  gcongr; exact norm_add_le _ _
        _ ≤ ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]
            gcongr
    calc |uVal φ δ t1 (x + Δx z)| ≤ C_u * (1 + ‖x + Δx z‖) := h_ugrowth t1 ht1_Icc _
      _ ≤ C_u * (1 + (‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g)) := by gcongr
      _ = C_u * (1 / Real.sqrt N) * ‖z‖ + C_u * (1 + ‖x‖ + (1 / (N : ℝ)) * C_g) := by ring
  have hint_inner : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ⟪v, z⟫) (stdGaussian _) :=
    (IsGaussian.memLp_dual (stdGaussian _) (innerSL ℝ v) 1 (by norm_num)).integrable le_rfl
  have hint_d1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => D1uVal φ δ t1 x (Δx z))
      (stdGaussian _) := by
    have heq : (fun z => D1uVal φ δ t1 x (Δx z)) = fun z =>
        (1 / Real.sqrt N) * ⟪v, z⟫ + (1 / (N : ℝ)) * ‖v‖ ^ 2 := by
      ext z
      rw [D1uVal_eq_inner_grad hφc hK hlip hδ t1 x (Δx z)]
      dsimp only [Δx]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [heq]
    exact (hint_inner.const_mul _).add (integrable_const _)
  have h_int_d1 : ∫ z : EuclideanSpace ℝ (Fin d), D1uVal φ δ t1 x (Δx z) ∂(stdGaussian _) =
      (1 / (N : ℝ)) * ‖v‖ ^ 2 := by
    have heq : (fun z => D1uVal φ δ t1 x (Δx z)) = fun z =>
        (1 / Real.sqrt N) * ⟪v, z⟫ + (1 / (N : ℝ)) * ‖v‖ ^ 2 := by
      ext z
      rw [D1uVal_eq_inner_grad hφc hK hlip hδ t1 x (Δx z)]
      dsimp only [Δx]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [heq, integral_add (hint_inner.const_mul _) (integrable_const _), integral_const_mul,
      integral_const]
    have h0 : ∫ z : EuclideanSpace ℝ (Fin d), ⟪v, z⟫ ∂(stdGaussian _) = 0 :=
      integral_strongDual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (innerSL ℝ v)
    rw [h0, mul_zero, zero_add]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨haddL, hsmulL, hcomm⟩ := D2uVal_bilinear hφc hK hlip hδ t1 x
  have haddR : ∀ h1 h2 h2', D2uVal φ δ t1 x h1 (h2 + h2') =
      D2uVal φ δ t1 x h1 h2 + D2uVal φ δ t1 x h1 h2' := by
    intro h1 h2 h2'; rw [hcomm, haddL, hcomm h2 h1, hcomm h2' h1]
  have hsmulR : ∀ c h1 h2, D2uVal φ δ t1 x h1 (c • h2) = c * D2uVal φ δ t1 x h1 h2 := by
    intro c h1 h2; rw [hcomm, hsmulL, hcomm h2 h1]
  have hD2_exp : (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t1 x (Δx z) (Δx z)) = fun z =>
      (1 / (N : ℝ)) * D2uVal φ δ t1 x z z +
        (1 / ((N : ℝ) * Real.sqrt N)) * (D2uVal φ δ t1 x z v + D2uVal φ δ t1 x v z) +
        (1 / (N : ℝ) ^ 2) * D2uVal φ δ t1 x v v := by
    ext z
    dsimp only [Δx]
    rw [haddL, haddR, haddR]
    simp_rw [hsmulL, hsmulR]
    have hsqN : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hN_pos.le]
    have h1 : (1 / Real.sqrt N) * ((1 / Real.sqrt N) * D2uVal φ δ t1 x z z) =
        (1 / (N : ℝ)) * D2uVal φ δ t1 x z z := by rw [← mul_assoc, hsqN]
    have h2 : (1 / Real.sqrt N) * ((1 / (N : ℝ)) * D2uVal φ δ t1 x z v) =
        (1 / ((N : ℝ) * Real.sqrt N)) * D2uVal φ δ t1 x z v := by ring
    have h3 : (1 / (N : ℝ)) * ((1 / Real.sqrt N) * D2uVal φ δ t1 x v z) =
        (1 / ((N : ℝ) * Real.sqrt N)) * D2uVal φ δ t1 x v z := by ring
    have h4 : (1 / (N : ℝ)) * ((1 / (N : ℝ)) * D2uVal φ δ t1 x v v) =
        (1 / (N : ℝ) ^ 2) * D2uVal φ δ t1 x v v := by ring
    rw [h1, h2, h3, h4]; ring
  have hint_d2zz : Integrable (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t1 x z z)
      (stdGaussian _) := by
    refine (hint_n2.const_mul C_u2).mono' ?_ ?_
    · have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t1 x z z) := by
        have hlin_c : ∀ ha, Continuous (fun h : EuclideanSpace ℝ (Fin d) =>
            D2uVal φ δ t1 x ha h) := by
          intro ha
          have heq : (fun h => D2uVal φ δ t1 x ha h) = fun h =>
              ∑ j : Fin d, h.ofLp j * D2uVal φ δ t1 x ha (EuclideanSpace.basisFun (Fin d) ℝ j) := by
            ext h; conv_lhs => rw [← sum_basisFun_eq h]
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; simpa using hsmulR 0 ha 0
            | insert j s hj ih =>
                rw [Finset.sum_insert hj, Finset.sum_insert hj, haddR, hsmulR, ih]
          rw [heq]
          exact continuous_finsetSum Finset.univ fun j _ =>
            ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
        have heq2 : (fun z => D2uVal φ δ t1 x z z) = fun z =>
            ∑ i : Fin d, z.ofLp i * D2uVal φ δ t1 x (EuclideanSpace.basisFun (Fin d) ℝ i) z := by
          ext z
          calc D2uVal φ δ t1 x z z
              = D2uVal φ δ t1 x (∑ i : Fin d, z.ofLp i • EuclideanSpace.basisFun (Fin d) ℝ i) z := by
                rw [sum_basisFun_eq]
            _ = ∑ i : Fin d, z.ofLp i * D2uVal φ δ t1 x (EuclideanSpace.basisFun (Fin d) ℝ i) z := by
                induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
                | empty => simp only [Finset.sum_empty]; rw [← zero_smul ℝ z, hsmulL, zero_mul]
                | insert i s hi ih =>
                    rw [Finset.sum_insert hi, Finset.sum_insert hi, haddL, hsmulL, ih]
        rw [heq2]
        exact continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul (hlin_c _)
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs]
      exact (h2_bd t1 x z z).trans_eq (by ring)
  have hint_d2zv : Integrable (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t1 x z v)
      (stdGaussian _) := by
    refine (hint_n1.const_mul (C_u2 * ‖v‖)).mono' ?_ ?_
    · have heq : (fun z => D2uVal φ δ t1 x z v) = fun z =>
          ∑ i : Fin d, z.ofLp i * D2uVal φ δ t1 x (EuclideanSpace.basisFun (Fin d) ℝ i) v := by
        ext z; conv_lhs => rw [← sum_basisFun_eq z]
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; simpa using hsmulL 0 0 v
        | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, haddL, hsmulL, ih]
      rw [heq]
      exact (continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs]
      exact (h2_bd t1 x z v).trans_eq (by ring)
  have hint_d2vz : Integrable (fun z : EuclideanSpace ℝ (Fin d) => D2uVal φ δ t1 x v z)
      (stdGaussian _) := by
    simpa only [hcomm v] using hint_d2zv
  have hint_d2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) (stdGaussian _) := by
    have hD2_exp' : (fun z => (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) = fun z =>
        (1 / 2 : ℝ) * ((1 / (N : ℝ)) * D2uVal φ δ t1 x z z +
          (1 / ((N : ℝ) * Real.sqrt N)) * (D2uVal φ δ t1 x z v + D2uVal φ δ t1 x v z) +
          (1 / (N : ℝ) ^ 2) * D2uVal φ δ t1 x v v) := by
      ext z; rw [congrFun hD2_exp z]
    rw [hD2_exp']
    exact (((hint_d2zz.const_mul _).add ((hint_d2zv.add hint_d2vz).const_mul _)).add
      (integrable_const _)).const_mul _
  obtain ⟨hIzz, hIzv, hIvz⟩ := integral_D2uVal_stdGaussian hφc hK hlip hδ t1 x v
  have h_int_d2 : ∫ z : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z) ∂(stdGaussian _) =
      (1 / (2 * N : ℝ)) * ∑ i : Fin d, D2uVal φ δ t1 x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
      (1 / (2 * (N : ℝ) ^ 2)) * D2uVal φ δ t1 x v v := by
    rw [integral_const_mul, hD2_exp,
      integral_add
        (f := fun z => (1 / (N : ℝ)) * D2uVal φ δ t1 x z z +
          (1 / ((N : ℝ) * Real.sqrt N)) * (D2uVal φ δ t1 x z v + D2uVal φ δ t1 x v z))
        (g := fun _ => (1 / (N : ℝ) ^ 2) * D2uVal φ δ t1 x v v)
        ((hint_d2zz.const_mul _).add ((hint_d2zv.add hint_d2vz).const_mul _))
        (integrable_const _),
      integral_add
        (f := fun z => (1 / (N : ℝ)) * D2uVal φ δ t1 x z z)
        (g := fun z => (1 / ((N : ℝ) * Real.sqrt N)) * (D2uVal φ δ t1 x z v + D2uVal φ δ t1 x v z))
        (hint_d2zz.const_mul _) ((hint_d2zv.add hint_d2vz).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (f := fun z => D2uVal φ δ t1 x z v) (g := fun z => D2uVal φ δ t1 x v z)
        hint_d2zv hint_d2vz,
      integral_const, hIzz, hIzv, hIvz]
    simp only [add_zero, mul_zero, probReal_univ, smul_eq_mul, one_mul]
    ring
  obtain ⟨hint_err, h_int_err⟩ := one_step_err_bound hN hCu3 hCg v hv_bd
  have h_tay_lb : ∀ z : EuclideanSpace ℝ (Fin d),
      uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z) +
          (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z) - C_u3 * ‖Δx z‖ ^ 3 ≤
        uVal φ δ t1 (x + Δx z) := by
    intro z
    linarith [(abs_le.mp (h_tay z)).1]
  have h_int_lb : uVal φ δ t1 x + (1 / (N : ℝ)) * ‖v‖ ^ 2 +
        (1 / (2 * N : ℝ)) * ∑ i : Fin d, D2uVal φ δ t1 x
          (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
        (1 / (2 * (N : ℝ) ^ 2)) * D2uVal φ δ t1 x v v -
        4 * C_u3 * (E3 + C_g ^ 3) / ((N : ℝ) * Real.sqrt N) ≤
      ∫ z : EuclideanSpace ℝ (Fin d), uVal φ δ t1 (x + Δx z) ∂(stdGaussian _) := by
    have h_mono := integral_mono
      ((((integrable_const (uVal φ δ t1 x)).add hint_d1).add hint_d2).sub hint_err)
      hint_u h_tay_lb
    have h_sub : ∫ z : EuclideanSpace ℝ (Fin d),
        ((uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z) +
          (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) - C_u3 * ‖Δx z‖ ^ 3) ∂(stdGaussian _) =
        ∫ z : EuclideanSpace ℝ (Fin d), (uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z) +
          (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) ∂(stdGaussian _) -
        ∫ z : EuclideanSpace ℝ (Fin d), C_u3 * ‖Δx z‖ ^ 3 ∂(stdGaussian _) :=
      integral_sub (((integrable_const (uVal φ δ t1 x)).add hint_d1).add hint_d2) hint_err
    have h_add2 : ∫ z : EuclideanSpace ℝ (Fin d), (uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z) +
          (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) ∂(stdGaussian _) =
        ∫ z : EuclideanSpace ℝ (Fin d), (uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z)) ∂(stdGaussian _) +
        ∫ z : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z) ∂(stdGaussian _) :=
      integral_add ((integrable_const (uVal φ δ t1 x)).add hint_d1) hint_d2
    have h_add1 : ∫ z : EuclideanSpace ℝ (Fin d), (uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z))
          ∂(stdGaussian _) =
        ∫ _z : EuclideanSpace ℝ (Fin d), uVal φ δ t1 x ∂(stdGaussian _) +
        ∫ z : EuclideanSpace ℝ (Fin d), D1uVal φ δ t1 x (Δx z) ∂(stdGaussian _) :=
      integral_add (integrable_const (uVal φ δ t1 x)) hint_d1
    have h_lhs_eq : ∫ z : EuclideanSpace ℝ (Fin d),
        ((uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z) +
          (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) - C_u3 * ‖Δx z‖ ^ 3) ∂(stdGaussian _) =
        uVal φ δ t1 x + (1 / (N : ℝ)) * ‖v‖ ^ 2 +
          (1 / (2 * N : ℝ)) * ∑ i : Fin d, D2uVal φ δ t1 x
            (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          (1 / (2 * (N : ℝ) ^ 2)) * D2uVal φ δ t1 x v v -
          ∫ z : EuclideanSpace ℝ (Fin d), C_u3 * ‖Δx z‖ ^ 3 ∂(stdGaussian _) := by
      rw [h_sub, h_add2, h_add1, integral_const, h_int_d1, h_int_d2]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      ring
    change ∫ z : EuclideanSpace ℝ (Fin d),
        ((uVal φ δ t1 x + D1uVal φ δ t1 x (Δx z) +
          (1 / 2 : ℝ) * D2uVal φ δ t1 x (Δx z) (Δx z)) - C_u3 * ‖Δx z‖ ^ 3) ∂(stdGaussian _) ≤
      ∫ z : EuclideanSpace ℝ (Fin d), uVal φ δ t1 (x + Δx z) ∂(stdGaussian _) at h_mono
    rw [h_lhs_eq] at h_mono
    linarith
  have hpde := pde_uVal hφc hK hlip hδ t1 x
  have hN2_le : ((N : ℝ) * Real.sqrt N) ≤ (N : ℝ) ^ 2 := by
    calc (N : ℝ) * Real.sqrt N ≤ (N : ℝ) * (N : ℝ) := by gcongr
      _ = (N : ℝ) ^ 2 := by ring
  have hmvt_lb : uVal φ δ t0 x + (1 / (N : ℝ)) * utVal φ δ t1 x - M_t / ((N : ℝ) * Real.sqrt N) ≤
      uVal φ δ t1 x := by
    have h1 := (abs_le.mp hmvt_t).1
    have h2 : M_t * (1 / (N : ℝ)) ^ 2 ≤ M_t / ((N : ℝ) * Real.sqrt N) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hMt (by positivity) hN2_le
    linarith only [h1, h2]
  have hd2vv_bd : -(1 / 2 : ℝ) * C_u2 * C_g ^ 2 / ((N : ℝ) * Real.sqrt N) ≤
      (1 / (2 * (N : ℝ) ^ 2)) * D2uVal φ δ t1 x v v := by
    have h1 : |D2uVal φ δ t1 x v v| ≤ C_u2 * C_g ^ 2 := by
      refine (h2_bd t1 x v v).trans ?_
      calc C_u2 * ‖v‖ * ‖v‖ ≤ C_u2 * C_g * C_g := by gcongr
        _ = C_u2 * C_g ^ 2 := by ring
    have h2 : -(C_u2 * C_g ^ 2) ≤ D2uVal φ δ t1 x v v := (abs_le.mp h1).1
    have h3 : (1 / (2 * (N : ℝ) ^ 2)) * (C_u2 * C_g ^ 2) ≤
        (1 / 2 : ℝ) * C_u2 * C_g ^ 2 / ((N : ℝ) * Real.sqrt N) := by
      calc (1 / (2 * (N : ℝ) ^ 2)) * (C_u2 * C_g ^ 2) =
            ((1 / 2 : ℝ) * C_u2 * C_g ^ 2) / (N : ℝ) ^ 2 := by ring
        _ ≤ ((1 / 2 : ℝ) * C_u2 * C_g ^ 2) / ((N : ℝ) * Real.sqrt N) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN2_le
    have h4 : 0 ≤ (1 / (2 * (N : ℝ) ^ 2)) * (C_u2 * C_g ^ 2) +
        (1 / (2 * (N : ℝ) ^ 2)) * D2uVal φ δ t1 x v v := by
      have h5 : 0 ≤ (1 / (2 * (N : ℝ) ^ 2)) * (C_u2 * C_g ^ 2 + D2uVal φ δ t1 x v v) :=
        mul_nonneg (by positivity) (by linarith only [h2])
      linarith only [h5, show (1 / (2 * (N : ℝ) ^ 2)) * (C_u2 * C_g ^ 2) +
        (1 / (2 * (N : ℝ) ^ 2)) * D2uVal φ δ t1 x v v =
        (1 / (2 * (N : ℝ) ^ 2)) * (C_u2 * C_g ^ 2 + D2uVal φ δ t1 x v v) by ring]
    linarith only [h3, h4, show -(1 / 2 : ℝ) * C_u2 * C_g ^ 2 / ((N : ℝ) * Real.sqrt N) =
      -(1 / 2 * C_u2 * C_g ^ 2 / ((N : ℝ) * Real.sqrt N)) by ring]
  have h_pde_mul : (1 / (N : ℝ)) * utVal φ δ t1 x +
      (1 / (2 * (N : ℝ))) * ∑ i : Fin d, D2uVal φ δ t1 x
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
      (1 / (2 * (N : ℝ))) * ‖v‖ ^ 2 = 0 := by
    dsimp [v]
    calc _ = (1 / (N : ℝ)) * (utVal φ δ t1 x + (1 / 2 : ℝ) * ∑ i : Fin d, D2uVal φ δ t1 x
            (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ i) +
          (1 / 2 : ℝ) * ‖gradUVal φ δ t1 x‖ ^ 2) := by ring
      _ = 0 := by rw [hpde, mul_zero]
  dsimp [C_step]
  have h_cstep_split : (M_t + (1 / 2 : ℝ) * C_u2 * C_g ^ 2 + 4 * C_u3 * (E3 + C_g ^ 3)) /
      ((N : ℝ) * Real.sqrt N) =
      M_t / ((N : ℝ) * Real.sqrt N) -
        (-(1 / 2 : ℝ) * C_u2 * C_g ^ 2 / ((N : ℝ) * Real.sqrt N)) +
        4 * C_u3 * (E3 + C_g ^ 3) / ((N : ℝ) * Real.sqrt N) := by ring
  have h_half_v : (1 / (N : ℝ)) * ‖v‖ ^ 2 - (1 / (2 * (N : ℝ))) * ‖v‖ ^ 2 =
      (1 / (2 * (N : ℝ))) * ‖v‖ ^ 2 := by ring
  have h_assoc : (∫ z : EuclideanSpace ℝ (Fin d), uVal φ δ t1 (x + Δx z) ∂(stdGaussian _)) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        uVal φ δ t1 (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v) ∂(stdGaussian _) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [Δx]; rw [add_assoc]
  dsimp only [t0, t1, v] at h_int_lb hmvt_lb hd2vv_bd h_pde_mul h_half_v h_assoc ⊢
  linarith only [h_int_lb, hmvt_lb, hd2vv_bd, h_pde_mul, h_half_v, h_cstep_split, h_assoc]

lemma last_step_u_lower_bound {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (δ : ℝ) :
    ∃ C_last : ℝ, 0 ≤ C_last ∧ ∀ (N : ℕ), 0 < N →
      ∀ x : EuclideanSpace ℝ (Fin d),
        uVal φ δ (((N - 1 : ℕ) : ℝ) / N) x - C_last / Real.sqrt N ≤
          ∫ z : EuclideanSpace ℝ (Fin d),
            phiMoll φ δ (x + (1 / Real.sqrt N) • z) ∂(stdGaussian _) := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip : ∀ a b, |ψ a - ψ b| ≤ K * ‖a - b‖ := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
  have hint_nexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      ‖z‖ * Real.exp (K * ‖z‖)) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 K
  set E_n := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)
  set E_ne := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * Real.exp (K * ‖z‖) ∂(stdGaussian _)
  have hEn : 0 ≤ E_n := integral_nonneg fun z => norm_nonneg z
  have hEne : 0 ≤ E_ne := integral_nonneg fun z => mul_nonneg (norm_nonneg z) (Real.exp_pos _).le
  refine ⟨K * (E_n + E_ne), by positivity, fun N hN x => ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsN_ge1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_cast)
  have hsqrt_eq : Real.sqrt (1 - ((N - 1 : ℕ) : ℝ) / N) = 1 / Real.sqrt N := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : 1 ≤ N := hN
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast, show 1 - ((N : ℝ) - 1) / N = 1 / N by field_simp [hN_pos.ne']; ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hint_ψ : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      ψ (x + (1 / Real.sqrt N) • z)) (stdGaussian _) := by
    refine ((hint_n.const_mul (K * (1 / Real.sqrt N))).add (integrable_const |ψ x|)).mono'
      (hψc.comp (continuous_add_smul _ _)).aestronglyMeasurable ?_
    filter_upwards with z
    change |ψ (x + (1 / Real.sqrt N) • z)| ≤ K * (1 / Real.sqrt N) * ‖z‖ + |ψ x|
    have h1 := hψlip (x + (1 / Real.sqrt N) • z) x
    simp only [add_sub_cancel_left] at h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    linarith [abs_sub_abs_le_abs_sub (ψ (x + (1 / Real.sqrt N) • z)) (ψ x),
      show K * (1 / Real.sqrt N * ‖z‖) = K * (1 / Real.sqrt N) * ‖z‖ by ring]
  have h_lhs_int : ψ x - (K * E_n) / Real.sqrt N ≤
      ∫ z : EuclideanSpace ℝ (Fin d), ψ (x + (1 / Real.sqrt N) • z) ∂(stdGaussian _) := by
    have h_eq : ψ x - (K * E_n) / Real.sqrt N =
        ∫ z : EuclideanSpace ℝ (Fin d), (ψ x - (K / Real.sqrt N) * ‖z‖) ∂(stdGaussian _) := by
      rw [integral_sub (integrable_const _) (hint_n.const_mul _), integral_const, integral_const_mul]
      simp only [probReal_univ, smul_eq_mul, one_mul]; ring
    rw [h_eq]
    refine integral_mono ((integrable_const _).sub (hint_n.const_mul _)) hint_ψ fun z => ?_
    have h1 := (abs_le.mp (hψlip (x + (1 / Real.sqrt N) • z) x)).1
    simp only [add_sub_cancel_left] at h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    linarith [show K * (1 / Real.sqrt N * ‖z‖) = (K / Real.sqrt N) * ‖z‖ by ring]
  have h_exp_ub : ∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (ψ (x + (1 / Real.sqrt N) • z)) ∂(stdGaussian _) ≤
      Real.exp (ψ x) * (1 + (K * E_ne) / Real.sqrt N) := by
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        Real.exp (ψ (x + (1 / Real.sqrt N) • z))) (stdGaussian _) := by
      simpa only [one_mul] using integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin 1
        (1 / Real.sqrt N) x
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        Real.exp (ψ x) * (1 + (K / Real.sqrt N) * (‖z‖ * Real.exp (K * ‖z‖))))
        (stdGaussian _) :=
      ((integrable_const _).add (hint_nexp.const_mul _)).const_mul _
    calc ∫ z, Real.exp (ψ (x + (1 / Real.sqrt N) • z)) ∂(stdGaussian _)
        ≤ ∫ z, Real.exp (ψ x) * (1 + (K / Real.sqrt N) * (‖z‖ * Real.exp (K * ‖z‖)))
            ∂(stdGaussian _) := by
          refine integral_mono hint1 hint2 fun z => ?_
          have h1 := (abs_le.mp (hψlip (x + (1 / Real.sqrt N) • z) x)).2
          simp only [add_sub_cancel_left] at h1
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
          have hle : ψ (x + (1 / Real.sqrt N) • z) ≤ ψ x + (K / Real.sqrt N) * ‖z‖ :=
            by linarith [show K * (1 / Real.sqrt N * ‖z‖) = (K / Real.sqrt N) * ‖z‖ by ring]
          set a : ℝ := (K / Real.sqrt N) * ‖z‖
          have ha : 0 ≤ a := by positivity
          have ha_le : a ≤ K * ‖z‖ := by
            dsimp [a]; rw [div_eq_mul_inv]
            have : (Real.sqrt N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsN_ge1
            calc K * (Real.sqrt N)⁻¹ * ‖z‖ = K * ‖z‖ * (Real.sqrt N)⁻¹ := by ring
              _ ≤ K * ‖z‖ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
              _ = K * ‖z‖ := mul_one _
          have hexp_bound : Real.exp a ≤ 1 + a * Real.exp (K * ‖z‖) := by
            have h_neg := Real.add_one_le_exp (-a)
            have h_prod : (1 - a) * Real.exp a ≤ 1 := by
              calc (1 - a) * Real.exp a ≤ Real.exp (-a) * Real.exp a :=
                    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have h_ea : Real.exp a ≤ Real.exp (K * ‖z‖) := Real.exp_le_exp.mpr ha_le
            calc Real.exp a ≤ 1 + a * Real.exp a := by linarith
              _ ≤ 1 + a * Real.exp (K * ‖z‖) := by gcongr
          calc Real.exp (ψ (x + (1 / Real.sqrt N) • z))
              ≤ Real.exp (ψ x + a) := Real.exp_le_exp.mpr hle
            _ = Real.exp (ψ x) * Real.exp a := Real.exp_add _ _
            _ ≤ Real.exp (ψ x) * (1 + a * Real.exp (K * ‖z‖)) :=
                mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
            _ = Real.exp (ψ x) * (1 + (K / Real.sqrt N) * (‖z‖ * Real.exp (K * ‖z‖))) := by
                dsimp [a]; ring
      _ = Real.exp (ψ x) * (1 + (K * E_ne) / Real.sqrt N) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hint_nexp.const_mul _),
            integral_const, integral_const_mul]
          simp only [probReal_univ, smul_eq_mul, one_mul]; ring
  have hv_pos : 0 < vLam ψ 1 (((N - 1 : ℕ) : ℝ) / N) x := vLam_pos hψc (by positivity) hψlin 1 _ x
  have hu_eq : uVal φ δ (((N - 1 : ℕ) : ℝ) / N) x =
      Real.log (∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (ψ (x + (1 / Real.sqrt N) • z)) ∂(stdGaussian _)) := by
    unfold uVal uLam vLam
    simp only [one_div, inv_one, one_mul, hsqrt_eq]
    rfl
  have h_log_ub : uVal φ δ (((N - 1 : ℕ) : ℝ) / N) x ≤ ψ x + (K * E_ne) / Real.sqrt N := by
    rw [hu_eq]
    have hv_pos' : 0 < ∫ z : EuclideanSpace ℝ (Fin d),
        Real.exp (ψ (x + (1 / Real.sqrt N) • z)) ∂(stdGaussian _) := by
      simpa only [vLam, one_mul, hsqrt_eq] using hv_pos
    have hlog := Real.log_le_log hv_pos' h_exp_ub
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    have hlog1 : Real.log (1 + (K * E_ne) / Real.sqrt N) ≤ (K * E_ne) / Real.sqrt N := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (K * E_ne) / Real.sqrt N by positivity)
      linarith
    linarith
  have : K * (E_n + E_ne) / Real.sqrt N = (K * E_n) / Real.sqrt N + (K * E_ne) / Real.sqrt N := by
    ring
  linarith

lemma evalBranch_1_ge {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : Continuous φ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_tot : ℝ, 0 ≤ C_tot ∧ ∀ N : ℕ, 1 < N →
      let v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun k x => if k + 1 < N then gradUVal φ δ (((k + 1 : ℕ) : ℝ) / N) x else 0
      uVal φ δ 0 0 - C_tot / Real.sqrt N ≤
        evalBranch N v_fun (phiMoll φ δ) 1 N 0 0 0 := by
  obtain ⟨C_step, hCstep, h_one⟩ := one_step_u_lower_bound hφc hK hlip hδ
  obtain ⟨C_last, hClast, h_last⟩ := last_step_u_lower_bound hφc hK hlip δ
  obtain ⟨C_g, _, _, _, hCg, _, _, _, hg_bd, _, _, _⟩ := uVal_bounds_package hφc hK hlip hδ
  refine ⟨C_step + C_last, by positivity, fun N hN => ?_⟩
  let v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k x => if k + 1 < N then gradUVal φ δ (((k + 1 : ℕ) : ℝ) / N) x else 0
  have hv_cont : ∀ k, Continuous (v_fun k) := fun k => by
    dsimp [v_fun]
    split_ifs
    · exact gradUVal_continuous_x hφc hK hlip hδ _
    · exact continuous_const
  have hv_bd : ∀ k x, ‖v_fun k x‖ ≤ C_g := fun k x => by
    dsimp [v_fun]
    split_ifs
    · exact hg_bd _ x
    · simpa using hCg
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψlip := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous (phiMoll φ δ) := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |phiMoll φ δ z| ≤ (K + |phiMoll φ δ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (phiMoll φ δ 0),
      abs_sub_abs_le_abs_sub (phiMoll φ δ z) (phiMoll φ δ 0)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have h_ind : ∀ m k : ℕ, 0 < m → m + k = N → ∀ x s : EuclideanSpace ℝ (Fin d),
      uVal φ δ ((k : ℝ) / N) x - (((m - 1 : ℕ) : ℝ) * C_step / ((N : ℝ) * Real.sqrt N) +
        C_last / Real.sqrt N) ≤ evalBranch N v_fun (phiMoll φ δ) 1 m k x s := by
    intro m
    induction m with
    | zero => intro k hm; omega
    | succ m ih =>
        intro k _ hmk x s
        by_cases hm0 : m = 0
        · subst hm0
          have hk_eq : k = N - 1 := by omega
          subst hk_eq
          have hv0 : v_fun (N - 1) x = 0 := by
            dsimp [v_fun]
            rw [if_neg (by omega)]
          unfold evalBranch
          rw [hv0]
          simp only [smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, sub_zero, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, zero_div]
          have heq : (fun z : EuclideanSpace ℝ (Fin d) =>
              evalBranch N v_fun (phiMoll φ δ) 1 0 (N - 1 + 1) (x + (1 / Real.sqrt N) • z) s) =
              fun z => phiMoll φ δ (x + (1 / Real.sqrt N) • z) := by
            ext z; unfold evalBranch; simp only [sub_self, zero_smul, add_zero]
          rw [heq]
          have := h_last N (by omega) x
          linarith
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have hk1_lt : k + 1 < N := by omega
          have hv_eq : v_fun k x = gradUVal φ δ (((k + 1 : ℕ) : ℝ) / N) x := by
            dsimp [v_fun]; rw [if_pos hk1_lt]
          have hψlip' : ∀ a b, |phiMoll φ δ a - phiMoll φ δ b| ≤
              (K + |phiMoll φ δ 0|) * ‖a - b‖ :=
            fun a b => (hψlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg _))
          have hint_eb := evalBranch_integrable N v_fun hv_cont hCg hv_bd hψc (by positivity)
            hψlip' hψlin 1 m k x s
          have hint_n1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
            simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
          obtain ⟨C_u, hCu, h_ugrowth⟩ := uLam_linear_growth hψc (by positivity) hψlip' hψlin zero_lt_one
          have ht1_Icc : (((k + 1 : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_pos).mpr (by norm_cast; omega)⟩
          have hu_cont : Continuous (uVal φ δ (((k + 1 : ℕ) : ℝ) / N)) :=
            continuous_of_lip (by positivity) (uLam_lipschitz hψc (by positivity) hψlip' hψlin zero_lt_one _)
          have hint_u : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
              uVal φ δ (((k + 1 : ℕ) : ℝ) / N)
                (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)) (stdGaussian _) := by
            refine ((hint_n1.const_mul (C_u * (1 / Real.sqrt N))).add
              (integrable_const (C_u * (1 + ‖x‖ + (1 / (N : ℝ)) * C_g)))).mono'
              (hu_cont.comp (continuous_add_smul_add x ((1 / N : ℝ) • v_fun k x)
                (1 / Real.sqrt N))).aestronglyMeasurable ?_
            filter_upwards with z
            rw [Real.norm_eq_abs]
            have hn : ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖ ≤
                ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g := by
              calc ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖
                  ≤ ‖x + (1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k x‖ := norm_add_le _ _
                _ ≤ ‖x‖ + ‖(1 / Real.sqrt N) • z‖ + ‖(1 / N : ℝ) • v_fun k x‖ := by
                    gcongr; exact norm_add_le _ _
                _ ≤ ‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                      Real.norm_of_nonneg (by positivity)]
                    gcongr; exact hv_bd k x
            calc |uVal φ δ _ (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)|
                ≤ C_u * (1 + ‖x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x‖) :=
                  h_ugrowth _ ht1_Icc _
              _ ≤ C_u * (1 + (‖x‖ + (1 / Real.sqrt N) * ‖z‖ + (1 / (N : ℝ)) * C_g)) := by gcongr
              _ = C_u * (1 / Real.sqrt N) * ‖z‖ + C_u * (1 + ‖x‖ + (1 / (N : ℝ)) * C_g) := by ring
          set err := ((m - 1 : ℕ) : ℝ) * C_step / ((N : ℝ) * Real.sqrt N) + C_last / Real.sqrt N
          have h_mono : (∫ z : EuclideanSpace ℝ (Fin d),
                uVal φ δ (((k + 1 : ℕ) : ℝ) / N)
                  (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)) - err ≤
              ∫ z : EuclideanSpace ℝ (Fin d), evalBranch N v_fun (phiMoll φ δ) 1 m (k + 1)
                (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x)
                (s + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _) := by
            have h_eq : (∫ z, uVal φ δ (((k + 1 : ℕ) : ℝ) / N)
                  (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x) ∂(stdGaussian _)) - err =
                ∫ z, (uVal φ δ (((k + 1 : ℕ) : ℝ) / N)
                  (x + (1 / Real.sqrt N) • z + (1 / N : ℝ) • v_fun k x) - err) ∂(stdGaussian _) := by
              rw [integral_sub hint_u (integrable_const _), integral_const]
              simp only [probReal_univ, smul_eq_mul, one_mul]
            rw [h_eq]
            refine integral_mono (hint_u.sub (integrable_const _)) hint_eb fun z => ?_
            exact ih (k + 1) hm_pos (by omega) _ _
          have h_step := h_one N hN k hk1_lt x
          rw [← hv_eq] at h_step
          dsimp only [evalBranch]
          have hcast_m : ((m + 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
            simp only [Nat.add_sub_cancel]
            norm_cast; omega
          have hsplit' : (((m - 1 : ℕ) : ℝ) + 1) * C_step / ((N : ℝ) * Real.sqrt N) + C_last / Real.sqrt N =
              err + C_step / ((N : ℝ) * Real.sqrt N) := by
            dsimp [err]; ring
          rw [hcast_m, hsplit']
          linarith
  have hN_spec := h_ind N 0 (by omega) (by omega) 0 0
  rw [Nat.cast_zero, zero_div] at hN_spec
  have h_err_le : (((N - 1 : ℕ) : ℝ) * C_step / ((N : ℝ) * Real.sqrt N) + C_last / Real.sqrt N) ≤
      (C_step + C_last) / Real.sqrt N := by
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by norm_cast; omega
    have h2 : ((N - 1 : ℕ) : ℝ) * C_step / ((N : ℝ) * Real.sqrt N) ≤ C_step / Real.sqrt N := by
      calc ((N - 1 : ℕ) : ℝ) * C_step / ((N : ℝ) * Real.sqrt N)
          ≤ (N : ℝ) * C_step / ((N : ℝ) * Real.sqrt N) := by gcongr
        _ = C_step / Real.sqrt N := by field_simp [hN_pos.ne']
    linarith [show (C_step + C_last) / Real.sqrt N = C_step / Real.sqrt N + C_last / Real.sqrt N by ring]
  linarith

lemma F_delta_convex_ineq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hφc : Continuous φ)
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 * uLam (phiMoll φ δ) 1 0 0 ≤
      uLam (phiMoll φ δ) (1 + ε) 0 0 + uLam (phiMoll φ δ) (1 - ε) 0 0 := by
  set ψ := phiMoll φ δ
  have hlin_φ : ∀ z, |φ z| ≤ (K + |φ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (φ 0), abs_sub_abs_le_abs_sub (φ z) (φ 0)]
  have hψ_conv : ConvexOn ℝ Set.univ ψ := phiMoll_convexOn hconv hlin_φ hφc δ
  have hψlip : ∀ a b, |ψ a - ψ b| ≤ K * ‖a - b‖ := phiMoll_lipschitz hK hlip hlin_φ hφc δ
  have hψc : Continuous ψ := continuous_of_lip hK hψlip
  have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
    intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
    nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
  obtain ⟨C_tot, hCtot, h_ge⟩ := evalBranch_1_ge hφc hK hlip hδ
  obtain ⟨C_g, _, _, _, hCg, _, _, _, hg_bd, _, _, _⟩ := uVal_bounds_package hφc hK hlip hδ
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * C_tot / η) ^ 2)
  set N : ℕ := max 2 N0
  have hN_gt1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_max_left 2 N0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsN_ge : 2 * C_tot / η < Real.sqrt N := by
    have h1 : (2 * C_tot / η) ^ 2 < (N : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_right 2 N0))
    rcases le_or_gt (2 * C_tot / η) 0 with hle | hlt
    · exact lt_of_le_of_lt hle hsN_pos
    · rw [← Real.sqrt_sq hlt.le]; exact Real.sqrt_lt_sqrt (by positivity) h1
  have h_err_lt : 2 * C_tot / Real.sqrt N < η := by
    rw [div_lt_iff₀ hsN_pos]
    have := (div_lt_iff₀ hη).mp hsN_ge
    linarith
  let v_fun : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k x => if k + 1 < N then gradUVal φ δ (((k + 1 : ℕ) : ℝ) / N) x else 0
  have hv_cont : ∀ k, Continuous (v_fun k) := fun k => by
    dsimp [v_fun]; split_ifs
    · exact gradUVal_continuous_x hφc hK hlip hδ _
    · exact continuous_const
  have hv_bd : ∀ k x, ‖v_fun k x‖ ≤ C_g := fun k x => by
    dsimp [v_fun]; split_ifs
    · exact hg_bd _ x
    · simpa using hCg
  have hψlip' : ∀ a b, |ψ a - ψ b| ≤ (K + |ψ 0|) * ‖a - b‖ :=
    fun a b => (hψlip a b).trans (by gcongr; exact le_add_of_nonneg_right (abs_nonneg _))
  have h_lb := h_ge N hN_gt1
  have h_cc := evalBranch_convex_combo N v_fun hv_cont hCg hv_bd hψ_conv hψc (by positivity)
    hψlip' hψlin hε0 hε1 N 0 0 0
  have h_ub_p := evalBranch_le_uLam N (by omega) v_fun hv_cont hCg hv_bd hψc (by positivity)
    hψlip' hψlin (by linarith : 0 < 1 + ε) N 0 (by omega) 0 0
  have h_ub_m := evalBranch_le_uLam N (by omega) v_fun hv_cont hCg hv_bd hψc (by positivity)
    hψlip' hψlin (by linarith : 0 < 1 - ε) N 0 (by omega) 0 0
  simp only [Nat.cast_zero, zero_div, smul_zero, add_zero] at h_ub_p h_ub_m
  change uLam ψ 1 0 0 - C_tot / Real.sqrt N ≤ evalBranch N v_fun ψ 1 N 0 0 0 at h_lb
  have h2_err : 2 * (C_tot / Real.sqrt N) < η := by
    linarith [show 2 * (C_tot / Real.sqrt N) = 2 * C_tot / Real.sqrt N by ring]
  linarith

lemma F_convex_ineq {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hφc : Continuous φ)
    {K : ℝ} (hK : 0 ≤ K) (hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖))
    (hnorm : (∫ x, Real.exp (φ x) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ uLam φ (1 + ε) 0 0 + uLam φ (1 - ε) 0 0 := by
  have hint_n : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖) (stdGaussian _) := by
    simpa using integrable_norm_pow_mul_exp_stdGaussian d 1 0
  set E_n := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂(stdGaussian _)
  have hEn : 0 ≤ E_n := integral_nonneg fun z => norm_nonneg z
  have hu_1 : uLam φ 1 0 0 = 0 := by
    unfold uLam vLam
    simp only [one_div, inv_one, one_mul, sub_zero, Real.sqrt_one, one_smul, zero_add]
    rw [hnorm, Real.log_one]
  have h_close : ∀ {δ : ℝ} (hδ : 0 < δ) {lam : ℝ} (hlam : 0 < lam),
      |uLam (phiMoll φ δ) lam 0 0 - uLam φ lam 0 0| ≤ δ * K * E_n := by
    intro δ hδ lam hlam
    set ψ := phiMoll φ δ
    have hψlip := phiMoll_lipschitz hK hlip hlin hφc δ
    have hψc : Continuous ψ := continuous_of_lip hK hψlip
    have hψlin : ∀ z, |ψ z| ≤ (K + |ψ 0|) * (1 + ‖z‖) := by
      intro z; have h1 := hψlip z 0; rw [sub_zero] at h1
      nlinarith [norm_nonneg z, abs_nonneg (ψ 0), abs_sub_abs_le_abs_sub (ψ z) (ψ 0)]
    have hdiff : ∀ z, |ψ z - φ z| ≤ δ * K * E_n := by
      intro z
      simpa only [abs_of_pos hδ] using phiMoll_sub_le hK hlip hlin hφc δ z
    have hvψ := vLam_pos hψc (by positivity) hψlin lam 0 0
    have hvφ := vLam_pos hφc hK hlin lam 0 0
    have hint_ψ := integrable_exp_mul_lip_stdGaussian hψc (by positivity) hψlin lam 1 0
    have hint_φ := integrable_exp_mul_lip_stdGaussian hφc hK hlin lam 1 0
    have hint_ψ' : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (lam * ψ z)) (stdGaussian _) := by
      simpa [one_smul] using hint_ψ
    have hint_φ' : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (lam * φ z)) (stdGaussian _) := by
      simpa [one_smul] using hint_φ
    have h_ub : vLam ψ lam 0 0 ≤ Real.exp (lam * (δ * K * E_n)) * vLam φ lam 0 0 := by
      unfold vLam
      simp only [sub_zero, Real.sqrt_one, one_smul, zero_add]
      rw [← integral_const_mul]
      refine integral_mono hint_ψ' (hint_φ'.const_mul _) fun z => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hdiff z)).2
      nlinarith
    have h_lb : vLam φ lam 0 0 ≤ Real.exp (lam * (δ * K * E_n)) * vLam ψ lam 0 0 := by
      unfold vLam
      simp only [sub_zero, Real.sqrt_one, one_smul, zero_add]
      rw [← integral_const_mul]
      refine integral_mono hint_φ' (hint_ψ'.const_mul _) fun z => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hdiff z)).1
      nlinarith
    have h_le1 : uLam ψ lam 0 0 - uLam φ lam 0 0 ≤ δ * K * E_n := by
      have hlog := Real.log_le_log hvψ h_ub
      rw [Real.log_mul (Real.exp_pos _).ne' hvφ.ne', Real.log_exp] at hlog
      unfold uLam; rw [one_div, ← mul_sub, inv_mul_le_iff₀ hlam]; linarith
    have h_le2 : uLam φ lam 0 0 - uLam ψ lam 0 0 ≤ δ * K * E_n := by
      have hlog := Real.log_le_log hvφ h_lb
      rw [Real.log_mul (Real.exp_pos _).ne' hvψ.ne', Real.log_exp] at hlog
      unfold uLam; rw [one_div, ← mul_sub, inv_mul_le_iff₀ hlam]; linarith
    exact abs_sub_le_iff.mpr ⟨h_le1, h_le2⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (4 * (K * E_n + 1))
  have hδ : 0 < δ := by positivity
  have hδ_bd : 4 * (δ * K * E_n) ≤ η := by
    dsimp [δ]
    have hne : K * E_n + 1 ≠ 0 := (by positivity : 0 < K * E_n + 1).ne'
    calc 4 * (η / (4 * (K * E_n + 1)) * K * E_n)
        = η * ((K * E_n) / (K * E_n + 1)) := by field_simp [hne]
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hη.le
      _ = η := mul_one η
  have h_ineq := F_delta_convex_ineq hconv hφc hK hlip hδ hε0 hε1
  have h1 := (abs_le.mp (h_close hδ zero_lt_one)).1
  have h2 := (abs_le.mp (h_close hδ (by linarith : 0 < 1 + ε))).2
  have h3 := (abs_le.mp (h_close hδ (by linarith : 0 < 1 - ε))).2
  linarith

lemma var_ge_two_mean {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv : ConvexOn ℝ Set.univ φ) {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ z, |φ z| ≤ K * (1 + ‖z‖))
    (hnorm : (∫ x, Real.exp (φ x) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = 1) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μ := γ.withDensity (fun x => ENNReal.ofReal (Real.exp (φ x)))
    2 * (∫ x, φ x ∂μ) ≤ ∫ x, (∫ y, (φ x - φ y) ^ 2 ∂μ) ∂μ := by
  have hlip : ∀ x y, |φ x - φ y| ≤ K * ‖x - y‖ := convexOn_lipschitz_of_linear_growth hconv hK hlin
  have hφc : Continuous φ := continuous_of_lip hK hlip
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set μ := γ.withDensity (fun x => ENNReal.ofReal (Real.exp (φ x)))
  let Z : ℝ → ℝ := fun lam => ∫ x, Real.exp (lam * φ x) ∂γ
  let Z1 : ℝ → ℝ := fun lam => ∫ x, φ x * Real.exp (lam * φ x) ∂γ
  let Z2 : ℝ → ℝ := fun lam => ∫ x, φ x ^ 2 * Real.exp (lam * φ x) ∂γ
  have h_exp_bd : ∀ lam ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ), ∀ p : ℕ,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) => |φ x| ^ p * Real.exp (lam * φ x)) γ := by
    intro lam hlam p
    have hint_dom : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        (2 * K) ^ p * Real.exp (2 * K) *
          (Real.exp (2 * K * ‖x‖) + ‖x‖ ^ p * Real.exp (2 * K * ‖x‖))) γ :=
      ((integrable_exp_mul_norm_stdGaussian d (2 * K)).add
        (integrable_norm_pow_mul_exp_stdGaussian d p (2 * K))).const_mul _
    refine hint_dom.mono'
      ((((hφc.measurable.abs.pow_const p).mul
        (Real.measurable_exp.comp (hφc.measurable.const_mul lam)))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
    have h_abs : |φ x| ≤ 2 * K * max 1 ‖x‖ := by
      calc |φ x| ≤ K * (1 + ‖x‖) := hlin x
        _ ≤ K * (2 * max 1 ‖x‖) := by
            gcongr; linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
        _ = 2 * K * max 1 ‖x‖ := by ring
    have h_p : |φ x| ^ p ≤ (2 * K) ^ p * (1 + ‖x‖ ^ p) := by
      calc |φ x| ^ p ≤ (2 * K * max 1 ‖x‖) ^ p := pow_le_pow_left₀ (abs_nonneg _) h_abs p
        _ = (2 * K) ^ p * (max 1 ‖x‖) ^ p := mul_pow _ _ _
        _ ≤ (2 * K) ^ p * (1 + ‖x‖ ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 ‖x‖ with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
            · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
    have h_e : Real.exp (lam * φ x) ≤ Real.exp (2 * K) * Real.exp (2 * K * ‖x‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : lam * φ x ≤ |lam| * |φ x| := le_trans (le_abs_self _) (abs_mul lam (φ x)).le
      have hlam_abs : |lam| ≤ 2 := by rw [abs_of_pos (by linarith [hlam.1])]; linarith [hlam.2]
      calc lam * φ x ≤ |lam| * |φ x| := h1
        _ ≤ 2 * (K * (1 + ‖x‖)) := mul_le_mul hlam_abs (hlin x) (abs_nonneg _) zero_le_two
        _ = 2 * K + 2 * K * ‖x‖ := by ring
    calc |φ x| ^ p * Real.exp (lam * φ x)
        ≤ ((2 * K) ^ p * (1 + ‖x‖ ^ p)) * (Real.exp (2 * K) * Real.exp (2 * K * ‖x‖)) :=
          mul_le_mul h_p h_e (Real.exp_pos _).le (by positivity)
      _ = (2 * K) ^ p * Real.exp (2 * K) *
            (Real.exp (2 * K * ‖x‖) + ‖x‖ ^ p * Real.exp (2 * K * ‖x‖)) := by ring
  have hZ_deriv : ∀ lam ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ), HasDerivAt Z (Z1 lam) lam := by
    intro lam hlam
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x => Real.exp (r * φ x)
    let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x => φ x * Real.exp (r * φ x)
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      (2 * K) ^ 1 * Real.exp (2 * K) *
        (Real.exp (2 * K * ‖x‖) + ‖x‖ ^ 1 * Real.exp (2 * K * ‖x‖))
    have h_ball : ∀ r ∈ Metric.ball lam (1 / 4 : ℝ), r ∈ Set.Ioo (1 / 4 : ℝ) (7 / 4 : ℝ) := by
      intro r hr
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_sub_lt_iff] at hr
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound)
      (Metric.ball_mem_nhds lam (by norm_num : (0 : ℝ) < 1 / 4))
      (Filter.Eventually.of_forall fun r =>
        (Real.continuous_exp.comp (hφc.const_mul r)).aestronglyMeasurable)
      ((h_exp_bd lam hlam 0).congr (ae_of_all _ fun x => by simp [F]))
      ((hφc.mul (Real.continuous_exp.comp (hφc.const_mul lam))).aestronglyMeasurable)
      (ae_of_all _ fun x r hr => ?_)
      (((integrable_exp_mul_norm_stdGaussian d (2 * K)).add
        (integrable_norm_pow_mul_exp_stdGaussian d 1 (2 * K))).const_mul _)
      (ae_of_all _ fun x r _ => by
        have hd := ((hasDerivAt_id r).mul_const (φ x)).exp
        exact hd.congr_deriv (by dsimp [F']; ring))).2
    have hrb := h_ball r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h_abs : |φ x| ≤ 2 * K * max 1 ‖x‖ := by
      calc |φ x| ≤ K * (1 + ‖x‖) := hlin x
        _ ≤ K * (2 * max 1 ‖x‖) := by gcongr; linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
        _ = 2 * K * max 1 ‖x‖ := by ring
    have h_p : |φ x| ≤ (2 * K) ^ 1 * (1 + ‖x‖ ^ 1) := by
      rw [pow_one, pow_one]
      calc |φ x| ≤ 2 * K * max 1 ‖x‖ := h_abs
        _ ≤ 2 * K * (1 + ‖x‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 ‖x‖ with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (norm_nonneg x)
    have h_e : Real.exp (r * φ x) ≤ Real.exp (2 * K) * Real.exp (2 * K * ‖x‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlam_abs : |r| ≤ 2 := by rw [abs_of_pos (by linarith [hrb.1])]; linarith [hrb.2]
      calc r * φ x ≤ |r| * |φ x| := le_trans (le_abs_self _) (abs_mul r (φ x)).le
        _ ≤ 2 * (K * (1 + ‖x‖)) := mul_le_mul hlam_abs (hlin x) (abs_nonneg _) zero_le_two
        _ = 2 * K + 2 * K * ‖x‖ := by ring
    calc |φ x| * Real.exp (r * φ x)
        ≤ ((2 * K) ^ 1 * (1 + ‖x‖ ^ 1)) * (Real.exp (2 * K) * Real.exp (2 * K * ‖x‖)) :=
          mul_le_mul h_p h_e (Real.exp_pos _).le (by positivity)
      _ = bound x := by dsimp [bound]; ring
  have hZ1_deriv : ∀ lam ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ), HasDerivAt Z1 (Z2 lam) lam := by
    intro lam hlam
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x => φ x * Real.exp (r * φ x)
    let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x => φ x ^ 2 * Real.exp (r * φ x)
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
      (2 * K) ^ 2 * Real.exp (2 * K) *
        (Real.exp (2 * K * ‖x‖) + ‖x‖ ^ 2 * Real.exp (2 * K * ‖x‖))
    have h_ball : ∀ r ∈ Metric.ball lam (1 / 4 : ℝ), r ∈ Set.Ioo (1 / 4 : ℝ) (7 / 4 : ℝ) := by
      intro r hr
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_sub_lt_iff] at hr
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound)
      (Metric.ball_mem_nhds lam (by norm_num : (0 : ℝ) < 1 / 4))
      (Filter.Eventually.of_forall fun r =>
        (hφc.mul (Real.continuous_exp.comp (hφc.const_mul r))).aestronglyMeasurable)
      (by
        refine (h_exp_bd lam hlam 1).mono'
          (hφc.mul (Real.continuous_exp.comp (hφc.const_mul lam))).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, pow_one])
      (((hφc.pow 2).mul (Real.continuous_exp.comp (hφc.const_mul lam))).aestronglyMeasurable)
      (ae_of_all _ fun x r hr => ?_)
      (((integrable_exp_mul_norm_stdGaussian d (2 * K)).add
        (integrable_norm_pow_mul_exp_stdGaussian d 2 (2 * K))).const_mul _)
      (ae_of_all _ fun x r _ => by
        have hd := (((hasDerivAt_id r).mul_const (φ x)).exp).const_mul (φ x)
        exact hd.congr_deriv (by dsimp [F']; ring))).2
    have hrb := h_ball r hr
    rw [Real.norm_eq_abs, abs_mul, abs_sq, ← sq_abs, abs_of_nonneg (Real.exp_pos _).le]
    have h_abs : |φ x| ≤ 2 * K * max 1 ‖x‖ := by
      calc |φ x| ≤ K * (1 + ‖x‖) := hlin x
        _ ≤ K * (2 * max 1 ‖x‖) := by gcongr; linarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖]
        _ = 2 * K * max 1 ‖x‖ := by ring
    have h_p : |φ x| ^ 2 ≤ (2 * K) ^ 2 * (1 + ‖x‖ ^ 2) := by
      calc |φ x| ^ 2 ≤ (2 * K * max 1 ‖x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
        _ = (2 * K) ^ 2 * (max 1 ‖x‖) ^ 2 := mul_pow _ _ _
        _ ≤ (2 * K) ^ 2 * (1 + ‖x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 ‖x‖ with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
            · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
    have h_e : Real.exp (r * φ x) ≤ Real.exp (2 * K) * Real.exp (2 * K * ‖x‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlam_abs : |r| ≤ 2 := by rw [abs_of_pos (by linarith [hrb.1])]; linarith [hrb.2]
      calc r * φ x ≤ |r| * |φ x| := le_trans (le_abs_self _) (abs_mul r (φ x)).le
        _ ≤ 2 * (K * (1 + ‖x‖)) := mul_le_mul hlam_abs (hlin x) (abs_nonneg _) zero_le_two
        _ = 2 * K + 2 * K * ‖x‖ := by ring
    calc |φ x| ^ 2 * Real.exp (r * φ x)
        ≤ ((2 * K) ^ 2 * (1 + ‖x‖ ^ 2)) * (Real.exp (2 * K) * Real.exp (2 * K * ‖x‖)) :=
          mul_le_mul h_p h_e (Real.exp_pos _).le (by positivity)
      _ = bound x := by dsimp [bound]; ring
  have hZ_pos : ∀ lam, 0 < Z lam := fun lam => by
    simpa [vLam] using vLam_pos hφc hK hlin lam 0 0
  let L : ℝ → ℝ := fun lam => Real.log (Z lam)
  let F : ℝ → ℝ := fun lam => (1 / lam) * L lam
  let F1 : ℝ → ℝ := fun lam => -(1 / lam ^ 2) * L lam + (1 / lam) * (Z1 lam / Z lam)
  let F2 : ℝ → ℝ := fun lam =>
    (2 / lam ^ 3) * L lam - (2 / lam ^ 2) * (Z1 lam / Z lam) +
      (1 / lam) * ((Z2 lam * Z lam - Z1 lam ^ 2) / Z lam ^ 2)
  have hF_deriv : ∀ lam ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ), HasDerivAt F (F1 lam) lam := by
    intro lam hlam
    have hlam0 : lam ≠ 0 := by linarith [hlam.1]
    have hL : HasDerivAt L (Z1 lam / Z lam) lam := (hZ_deriv lam hlam).log (hZ_pos lam).ne'
    have hinv : HasDerivAt (fun r : ℝ => 1 / r) (-(1 / lam ^ 2)) lam := by
      simpa [one_div, inv_pow] using (hasDerivAt_inv hlam0)
    exact (hinv.mul hL).congr_deriv (by dsimp [F1])
  have hF1_deriv : ∀ lam ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ), HasDerivAt F1 (F2 lam) lam := by
    intro lam hlam
    have hlam0 : lam ≠ 0 := by linarith [hlam.1]
    have hZ0 : Z lam ≠ 0 := (hZ_pos lam).ne'
    have hL : HasDerivAt L (Z1 lam / Z lam) lam := (hZ_deriv lam hlam).log hZ0
    have hR : HasDerivAt (fun r => Z1 r / Z r) ((Z2 lam * Z lam - Z1 lam ^ 2) / Z lam ^ 2) lam := by
      have hd := (hZ1_deriv lam hlam).div (hZ_deriv lam hlam) hZ0
      refine hd.congr_deriv ?_; ring
    have hd_a : HasDerivAt (fun r : ℝ => -(1 / r ^ 2)) (2 / lam ^ 3) lam := by
      have hd := ((hasDerivAt_pow 2 lam).inv (pow_ne_zero 2 hlam0)).neg
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
        simp [one_div])).congr_deriv ?_
      field_simp [hlam0]; ring
    have hd_b : HasDerivAt (fun r : ℝ => 1 / r) (-(1 / lam ^ 2)) lam := by
      simpa [one_div] using hasDerivAt_inv hlam0
    refine ((hd_a.mul hL).add (hd_b.mul hR)).congr_deriv ?_
    dsimp [F2]; ring
  have hZ_1 : Z 1 = 1 := by simpa [Z, one_mul] using hnorm
  have hL_1 : L 1 = 0 := by simp [L, hZ_1]
  have hF_1 : F 1 = 0 := by simp [F, hL_1]
  have hF1_1 : F1 1 = Z1 1 := by simp [F1, hL_1, hZ_1]
  have hF2_1 : F2 1 = Z2 1 - Z1 1 ^ 2 - 2 * Z1 1 := by
    simp only [F2, one_pow, div_one, hL_1, mul_zero, zero_sub, hZ_1, mul_one, one_div, inv_one]
    ring
  let g : ℝ → ℝ := fun ε => F (1 + ε) + F (1 - ε)
  let g' : ℝ → ℝ := fun ε => F1 (1 + ε) - F1 (1 - ε)
  have hg_0 : g 0 = 0 := by simp [g, hF_1]
  have hg'_0 : g' 0 = 0 := by simp [g']
  have hg_deriv : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 4 : ℝ), HasDerivAt g (g' ε) ε := by
    intro ε hε
    have hp : 1 + ε ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hm : 1 - ε ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have dp := (hF_deriv (1 + ε) hp).comp ε ((hasDerivAt_const ε (1 : ℝ)).add (hasDerivAt_id ε))
    have dm := (hF_deriv (1 - ε) hm).comp ε ((hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id ε))
    exact (dp.add dm).congr_deriv (by dsimp [g']; ring)
  have hg'_deriv0 : HasDerivAt g' (2 * F2 1) 0 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
    have dp := (hF1_deriv 1 h1).comp_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))) (by norm_num)
    have dm := (hF1_deriv 1 h1).comp_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))) (by norm_num)
    exact (dp.sub dm).congr_deriv (by ring)
  have hF_eq_uLam : ∀ {lam : ℝ} (hlam : 0 < lam), F lam = uLam φ lam 0 0 := by
    intro lam hlam
    unfold uLam vLam
    simp only [sub_zero, Real.sqrt_one, one_smul, zero_add]
    rfl
  have hg_nonneg : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4 : ℝ), 0 ≤ g ε := by
    intro ε hε
    dsimp [g]
    rw [hF_eq_uLam (by linarith [hε.1] : 0 < 1 + ε),
      hF_eq_uLam (by linarith [hε.2] : 0 < 1 - ε)]
    exact F_convex_ineq hconv hφc hK hlip hlin hnorm hε.1 (by linarith [hε.2])
  have hc_exists : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ c < 1 / ((n : ℝ) + 5) ∧ 0 ≤ g' c := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 5)
    have hε0 : 0 < ε := by positivity
    have hε4 : ε < 1 / 4 := by
      dsimp [ε]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h_cont : ContinuousOn g (Set.Icc 0 ε) := fun x hx =>
      (hg_deriv x ⟨hx.1, hx.2.trans hε4.le⟩).continuousAt.continuousWithinAt
    have h_diff : ∀ x ∈ Set.Ioo 0 ε, HasDerivAt g (g' x) x := fun x hx =>
      hg_deriv x ⟨hx.1.le, hx.2.le.trans hε4.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hε0 h_cont h_diff
    refine ⟨c, hc.1, hc.2, ?_⟩
    rw [hslope, hg_0, sub_zero, sub_zero]
    exact div_nonneg (hg_nonneg ε ⟨hε0, hε4⟩) hε0.le
  choose c hc_pos hc_lt hc_nonneg using hc_exists
  have hc_tend : Filter.Tendsto c Filter.atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => (hc_pos n).ne'⟩
    have h_ub : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 5)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun n => (hc_pos n).le) (fun n => (hc_lt n).le) h_ub
  have hslope_tend := (hasDerivAt_iff_tendsto_slope.mp hg'_deriv0).comp hc_tend
  have hslope_nn : ∀ n : ℕ, 0 ≤ slope g' 0 (c n) := by
    intro n
    rw [slope_def_field, hg'_0, sub_zero, sub_zero]
    exact div_nonneg (hc_nonneg n) (hc_pos n).le
  have h2F2_nn : 0 ≤ 2 * F2 1 :=
    ge_of_tendsto hslope_tend (Filter.Eventually.of_forall hslope_nn)
  have hvar_ge : 2 * Z1 1 ≤ Z2 1 - Z1 1 ^ 2 := by linarith
  have hZ1_nn : 0 ≤ Z1 1 := by
    have hint_phi_exp : Integrable (fun x : EuclideanSpace ℝ (Fin d) => φ x * Real.exp (φ x)) γ := by
      have h1 := h_exp_bd 1 ⟨by norm_num, by norm_num⟩ 1
      refine h1.mono' (hφc.mul (Real.continuous_exp.comp hφc)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, pow_one, one_mul]
    have hint_exp : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (φ x)) γ := by
      simpa only [pow_zero, one_mul] using h_exp_bd 1 ⟨by norm_num, by norm_num⟩ 0
    have h_le : ∫ x, (Real.exp (φ x) - φ x * Real.exp (φ x)) ∂γ ≤ 1 := by
      calc ∫ x, (Real.exp (φ x) - φ x * Real.exp (φ x)) ∂γ
          ≤ ∫ _x : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂γ := by
            refine integral_mono (hint_exp.sub hint_phi_exp) (integrable_const _) fun x => ?_
            have h1 := Real.add_one_le_exp (-φ x)
            have h2 := mul_le_mul_of_nonneg_right (show 1 - φ x ≤ Real.exp (-φ x) by linarith)
              (Real.exp_pos (φ x)).le
            rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
            linarith
        _ = 1 := by simp [γ, probReal_univ]
    rw [integral_sub hint_exp hint_phi_exp, hnorm] at h_le
    dsimp [Z1]; simp only [one_mul] at h_le ⊢; linarith
  have h_prob : IsProbabilityMeasure μ := by
    constructor
    dsimp [μ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h_exp_int : Integrable (fun x => Real.exp (φ x)) γ := by
      simpa only [pow_zero, one_mul] using h_exp_bd 1 ⟨by norm_num, by norm_num⟩ 0
    rw [← ofReal_integral_eq_lintegral_ofReal h_exp_int (ae_of_all _ fun x => (Real.exp_pos _).le),
      hnorm, ENNReal.ofReal_one]
  have hint_φ_μ : Integrable φ μ := by
    dsimp [μ]
    rw [integrable_withDensity_iff_integrable_smul' (hφc.measurable.exp.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h1 := h_exp_bd 1 ⟨by norm_num, by norm_num⟩ 1
    refine h1.mono'
      ((hφc.measurable.exp.ennreal_ofReal.ennreal_toReal.smul hφc.measurable).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le, pow_one, one_mul, mul_comm]
  have hint_φ2_μ : Integrable (fun x => φ x ^ 2) μ := by
    dsimp [μ]
    rw [integrable_withDensity_iff_integrable_smul' (hφc.measurable.exp.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h2 := h_exp_bd 1 ⟨by norm_num, by norm_num⟩ 2
    refine h2.mono'
      ((hφc.measurable.exp.ennreal_ofReal.ennreal_toReal.smul
        (hφc.measurable.pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le, abs_sq, ← sq_abs, one_mul, mul_comm]
  have hE1_eq : ∫ x, φ x ∂μ = Z1 1 := by
    dsimp [μ, Z1]
    rw [integral_withDensity_eq_integral_toReal_smul (hφc.measurable.exp.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm, one_mul]
  have hE2_eq : ∫ x, φ x ^ 2 ∂μ = Z2 1 := by
    dsimp [μ, Z2]
    rw [integral_withDensity_eq_integral_toReal_smul (hφc.measurable.exp.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm, one_mul]
  have h_inner_y : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, (φ x - φ y) ^ 2 ∂μ = φ x ^ 2 - 2 * φ x * Z1 1 + Z2 1 := by
    intro x
    have hlin_y : ∫ y, ((φ x ^ 2 - (2 * φ x) * φ y) + φ y ^ 2) ∂μ =
        ∫ y, (φ x ^ 2 - (2 * φ x) * φ y) ∂μ + ∫ y, φ y ^ 2 ∂μ :=
      integral_add ((integrable_const _).sub (hint_φ_μ.const_mul _)) hint_φ2_μ
    have hsub_y : ∫ y, (φ x ^ 2 - (2 * φ x) * φ y) ∂μ =
        ∫ _y : EuclideanSpace ℝ (Fin d), φ x ^ 2 ∂μ - ∫ y, (2 * φ x) * φ y ∂μ :=
      integral_sub (integrable_const _) (hint_φ_μ.const_mul _)
    have heq : (fun y => (φ x - φ y) ^ 2) = fun y => (φ x ^ 2 - (2 * φ x) * φ y) + φ y ^ 2 := by
      ext y; ring
    rw [heq, hlin_y, hsub_y, integral_const, integral_const_mul, hE1_eq, hE2_eq]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have h_double : ∫ x, (∫ y, (φ x - φ y) ^ 2 ∂μ) ∂μ = 2 * (Z2 1 - Z1 1 ^ 2) := by
    have hcongr : ∫ x, (∫ y, (φ x - φ y) ^ 2 ∂μ) ∂μ =
        ∫ x, ((φ x ^ 2 - φ x * (2 * Z1 1)) + Z2 1) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [h_inner_y x]; ring
    have hlin_x : ∫ x, ((φ x ^ 2 - φ x * (2 * Z1 1)) + Z2 1) ∂μ =
        ∫ x, (φ x ^ 2 - φ x * (2 * Z1 1)) ∂μ + ∫ _x : EuclideanSpace ℝ (Fin d), Z2 1 ∂μ :=
      integral_add (hint_φ2_μ.sub (hint_φ_μ.mul_const _)) (integrable_const _)
    have hsub_x : ∫ x, (φ x ^ 2 - φ x * (2 * Z1 1)) ∂μ =
        ∫ x, φ x ^ 2 ∂μ - ∫ x, φ x * (2 * Z1 1) ∂μ :=
      integral_sub hint_φ2_μ (hint_φ_μ.mul_const _)
    rw [hcongr, hlin_x, hsub_x, integral_mul_const, integral_const, hE2_eq, hE1_eq]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  dsimp only
  rw [hE1_eq, h_double]
  linarith

end OMA.S_mo_344216_Proof

theorem OMA.solution : type_of% @OMA.S_mo_344216.main := by
  intro d φ hconv ⟨K, hK, hlin⟩ γ hnorm μ
  exact OMA.S_mo_344216_Proof.var_ge_two_mean φ hconv hK hlin hnorm
