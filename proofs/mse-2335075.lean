import OMAStatements.S_mse_2335075
import Mathlib

namespace OMAProofMse2335075
open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped RealInnerProductSpace MatrixOrder

noncomputable abbrev Φ := cdf (gaussianReal 0 1)

lemma mem_iff_quantile_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : ℝ) :
    p ≤ Φ y ↔ sInf {x : ℝ | p ≤ Φ x} ≤ y := by
  set A := {x : ℝ | p ≤ Φ x} with hA
  have hne : A.Nonempty := by
    have := (tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually (Ioi_mem_nhds hp1)
    obtain ⟨x, hx⟩ := this.exists
    exact ⟨x, le_of_lt hx⟩
  have hbdd : BddBelow A := by
    have := (tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (Iio_mem_nhds hp0)
    obtain ⟨x0, hx0⟩ := this.exists_forall_of_atBot
    refine ⟨x0, fun a ha => ?_⟩
    by_contra h
    push Not at h
    have := hx0 a h.le
    exact absurd ha (not_le.mpr this)
  constructor
  · intro hy
    exact csInf_le hbdd hy
  · intro hy
    have hq : p ≤ Φ (sInf A) := by
      have hrc : ContinuousWithinAt (cdf (gaussianReal 0 1)) (Ioi (sInf A)) (sInf A) :=
        ((cdf (gaussianReal 0 1)).right_continuous (sInf A)).mono Ioi_subset_Ici_self
      apply ge_of_tendsto hrc
      have : ∀ z ∈ Ioi (sInf A), p ≤ Φ z := by
        intro z hz
        obtain ⟨a, ha, haz⟩ := exists_lt_of_csInf_lt hne hz
        exact le_trans ha (monotone_cdf _ haz.le)
      exact eventually_nhdsWithin_of_forall this
    exact le_trans hq (monotone_cdf _ hy)

lemma cdf_neg_lt_half {x : ℝ} (hx : x < 0) : Φ x < 1 / 2 := by
  have hsymm : (gaussianReal 0 1).real (Iic x) = (gaussianReal 0 1).real (Ici (-x)) := by
    have h := gaussianReal_map_neg (μ := (0:ℝ)) (v := 1)
    rw [neg_zero] at h
    conv_rhs => rw [← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext z; simp
  have hpos : 0 < (gaussianReal 0 1).real (Ioo x (-x)) := by
    have hac := gaussianReal_absolutelyContinuous' (0:ℝ) (v := 1) one_ne_zero
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · intro h0
      have := hac h0
      rw [Real.volume_Ioo] at this
      simp at this
      linarith
    · exact measure_ne_top _ _
  have hsum : (gaussianReal 0 1).real (Iic x) + (gaussianReal 0 1).real (Ioo x (-x)) +
      (gaussianReal 0 1).real (Ici (-x)) = 1 := by
    rw [← measureReal_union, ← measureReal_union]
    · have : Iic x ∪ Ioo x (-x) ∪ Ici (-x) = univ := by
        ext z; simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici, mem_univ, iff_true]
        by_cases h1 : z ≤ x
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : -x ≤ z
          · exact Or.inr h2
          · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      rw [this]; simp
    · rw [Set.disjoint_left]; intro z hz hz'
      simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici] at hz hz'
      rcases hz with h | ⟨h1, h2⟩ <;> linarith
    · exact measurableSet_Ici
    · rw [Set.disjoint_left]; intro z hz hz'
      simp only [mem_Iic, mem_Ioo] at hz hz'
      linarith [hz'.1]
    · exact measurableSet_Ioo
  rw [cdf_eq_real]
  linarith


lemma quantile_nonneg {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    0 ≤ sInf {x : ℝ | p ≤ Φ x} := by
  by_contra h
  push Not at h
  have h1 := (mem_iff_quantile_le (by linarith) hp1 (sInf {x : ℝ | p ≤ Φ x})).mpr le_rfl
  have h2 := cdf_neg_lt_half h
  linarith

variable {n : ℕ}

lemma law (mean : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian mean S).map (fun ξ => ⟪ξ, x⟫) =
      gaussianReal ⟪mean, x⟫ (x ⬝ᵥ S *ᵥ x).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian mean S) (innerSL ℝ x)
  have hf : (fun ξ : EuclideanSpace ℝ (Fin n) => ⟪ξ, x⟫) = ⇑(innerSL ℝ x) := by
    funext ξ; simp [real_inner_comm]
  rw [hf, h]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
    simp [real_inner_comm]
  · congr 1
    rw [← covarianceBilin_multivariateGaussian (μ := mean) hS x x,
      covarianceBilin_self IsGaussian.memLp_two_id]
    rfl

lemma norm_sq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 = x ⬝ᵥ S *ᵥ x := by
  have hsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
    hsa.adjoint_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hS.nonneg, real_inner_comm, inner_toEuclideanCLM]


lemma tail (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    (gaussianReal m (σ ^ 2).toNNReal).real (Ici b) = 1 - Φ ((b - m) / σ) := by
  have h1 : gaussianReal m (σ ^ 2).toNNReal =
      ((gaussianReal 0 1).map (σ * ·)).map (· + m) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [h1, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.preimage (by fun_prop))]
  have : (σ * ·) ⁻¹' ((· + m) ⁻¹' Ici b) = Ici ((b - m) / σ) := by
    ext z
    simp only [mem_preimage, mem_Ici, div_le_iff₀ hσ]
    constructor <;> intro <;> linarith
  rw [this]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real,
    measureReal_congr Iio_ae_eq_Iic]

end OMAProofMse2335075

open MeasureTheory ProbabilityTheory Matrix Set OMAProofMse2335075 in
open scoped RealInnerProductSpace MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_mse_2335075.main := by
  intro n mean S b ε hS hε0 hε1
  have hq0 : 0 ≤ OMA.S_mse_2335075.standardNormalQuantile (1 - ε) :=
    quantile_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · intro x hx y hy a c ha hc hac
    simp only [mem_ofPred_eq, OMA.S_mse_2335075.gaussianSOCConstraint] at hx hy ⊢
    set q := OMA.S_mse_2335075.standardNormalQuantile (1 - ε)
    set L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hn : ‖L (a • x + c • y)‖ ≤ a * ‖L x‖ + c * ‖L y‖ := by
      rw [map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
    have hin : ⟪mean, a • x + c • y⟫ = a * ⟪mean, x⟫ + c * ⟪mean, y⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hin]
    have h1 := mul_le_mul_of_nonneg_left hn hq0
    have h2 := mul_le_mul_of_nonneg_left hx ha
    have h3 := mul_le_mul_of_nonneg_left hy hc
    have hb : b = a * b + c * b := by rw [← add_mul, hac, one_mul]
    nlinarith
  · intro x hv
    set L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hsq := norm_sq hS x
    have hσ : 0 < ‖L x‖ := by
      rcases (norm_nonneg (L x)).lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hsq; simp at hsq; linarith
    have hP : OMA.S_mse_2335075.gaussianViolationProbability mean S x b =
        1 - Φ ((b - ⟪mean, x⟫) / ‖L x‖) := by
      unfold OMA.S_mse_2335075.gaussianViolationProbability
      have hset : {ξ : EuclideanSpace ℝ (Fin n) | b ≤ ⟪ξ, x⟫} =
          (fun ξ => ⟪ξ, x⟫) ⁻¹' Ici b := rfl
      rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ici, law mean hS x,
        ← hsq, tail _ hσ]
    rw [hP]
    unfold OMA.S_mse_2335075.gaussianSOCConstraint OMA.S_mse_2335075.standardNormalQuantile
    have key := mem_iff_quantile_le (p := 1 - ε) (by linarith) (by linarith)
      ((b - ⟪mean, x⟫) / ‖L x‖)
    simp only [OMA.S_mse_2335075.standardNormalCdf]
    rw [← le_div_iff₀ hσ, ← key]
    constructor <;> intro h <;> linarith
