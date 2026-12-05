import OMAStatements.S_mo_220311
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_220311
open scoped RealInnerProductSpace

namespace OMA.P_mo_220311

noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

lemma at_square (k : ℕ) (hk : 0 < k) (A c : ℝ) (h : Bound (k ^ 2) A c) :
    1 ≤ A * Real.exp (-c * ((k : ℝ) / 2) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin (k ^ 2))
  let μ := bernoulliMeasure (1 : ℝ) (-1) half
  let prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let ones : E := WithLp.toLp 2 (fun _ => 1)
  let v : E := WithLp.toLp 2 (fun _ => 1 / (k : ℝ))
  let X (s : ℝ) : E := s • ones
  let f (x : E) := ⟪v, x⟫
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnormsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v, nsmul_eq_mul]
    field_simp
  have hnorm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hX : Measurable X := by dsimp [X]; fun_prop
  have hlip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    dsimp [f]
    rw [← inner_sub_right]
    simpa [hnorm] using abs_real_inner_le_norm v (x - y)
  have hXs (s : ℝ) (i : Fin (k ^ 2)) : X s i = s := by
    change s * 1 = s
    exact mul_one s
  have hval (s : ℝ) : f (X s) = (k : ℝ) * s := by
    dsimp [f]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, v, hXs, nsmul_eq_mul]
    field_simp
  have hmgf (i : Fin (k ^ 2)) (a : ℝ) :
      Integrable (fun s => Real.exp (a * X s i)) μ ∧
      (∫ s, Real.exp (a * X s i) ∂μ) ≤ Real.exp (a ^ 2 / 2) := by
    refine ⟨integrable_bernoulliMeasure _ _ _ _, ?_⟩
    unfold μ
    rw [integral_bernoulliMeasure]
    simp only [hXs, mul_one, mul_neg, half, smul_eq_mul]
    convert Real.cosh_le_exp_half_sq a using 1
    rw [Real.cosh_eq]
    ring
  have hmean : (∫ s, f (X s) ∂μ) = 0 := by
    unfold μ
    rw [integral_bernoulliMeasure]
    simp [hval, half, smul_eq_mul]
    ring
  have hevent : MeasurableSet {s : ℝ | (k : ℝ) / 2 < |f (X s) - (∫ u, f (X u) ∂μ)|} := by
    exact measurableSet_lt measurable_const
      (((hlip.continuous.measurable.comp hX).sub measurable_const).abs)
  have hmass : μ.real {s : ℝ | (k : ℝ) / 2 < |f (X s) - (∫ u, f (X u) ∂μ)|} = 1 := by
    have hpos : (1 : ℝ) ∈ {s : ℝ | (k : ℝ) / 2 < |f (X s) - (∫ u, f (X u) ∂μ)|} := by
      rw [Set.mem_ofPred_eq, hmean, sub_zero, hval, mul_one, abs_of_pos hk']
      linarith
    have hneg : (-1 : ℝ) ∈ {s : ℝ | (k : ℝ) / 2 < |f (X s) - (∫ u, f (X u) ∂μ)|} := by
      rw [Set.mem_ofPred_eq, hmean, sub_zero, hval, mul_neg, mul_one, abs_neg, abs_of_pos hk']
      linarith
    exact bernoulliMeasure_real_apply_of_mem_of_mem half hevent hpos hneg
  have hb := h ℝ μ X f hX hmgf hlip (integrable_bernoulliMeasure _ _ _ _) (k / 2) (by positivity)
  rwa [hmass] at hb

end OMA.P_mo_220311

open OMA.P_mo_220311

theorem OMA.solution : type_of% @OMA.S_mo_220311.main := by
  constructor
  · intro c hc h
    have hb := at_square 1 (by decide) 1 c (by simpa using h)
    norm_num at hb
    linarith
  · intro A c hA hc
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (4 * A / c))
    have hk₁ : 1 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have hk₀ : 0 < k := by exact_mod_cast (zero_lt_one.trans hk₁)
    refine ⟨k ^ 2, ?_⟩
    intro h
    have hb := at_square k hk₀ A c h
    have hlin : 4 * A < (k : ℝ) * c :=
      (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hk)
    have hsq : A < c * ((k : ℝ) / 2) ^ 2 := by
      have hkc : 0 < (k : ℝ) * c := by positivity
      nlinarith [mul_lt_mul_of_pos_left hk₁ hkc]
    have hexp : A < Real.exp (c * ((k : ℝ) / 2) ^ 2) :=
      hsq.trans_le (by linarith [Real.add_one_le_exp (c * ((k : ℝ) / 2) ^ 2)])
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hb
    exact (not_le_of_gt hexp) (by
      simpa using (le_div_iff₀ (Real.exp_pos _)).mp hb)
