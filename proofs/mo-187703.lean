import OMAStatements.S_mo_187703
import Mathlib

namespace OMA.S_mo_187703

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

private lemma smoothLaw_stdGauss : SmoothLaw (gaussianReal 0 1) := by
  refine ⟨gaussianPDFReal 0 1, ?_, fun x => gaussianPDFReal_nonneg 0 1 x, ?_⟩
  · unfold gaussianPDFReal
    exact contDiff_const.mul
      (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const _))
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl

private lemma stdGauss_Iic_zero : ((gaussianReal 0 1) (Set.Iic 0)).toReal = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  have hsym : (gaussianReal 0 1) (Set.Iic 0) = (gaussianReal 0 1) (Set.Ici 0) := by
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by
      ext x; simp
    calc (gaussianReal 0 1) (Set.Iic 0)
        = (gaussianReal 0 1) (Neg.neg ⁻¹' Set.Ici 0) := by rw [hpre]
      _ = ((gaussianReal 0 1).map Neg.neg) (Set.Ici 0) :=
          (Measure.map_apply measurable_neg measurableSet_Ici).symm
      _ = (gaussianReal 0 1) (Set.Ici 0) := by rw [hneg]
  have hzero : (gaussianReal 0 1) {0} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  have hsum : (gaussianReal 0 1) (Set.Iic 0) + (gaussianReal 0 1) (Set.Ici 0) = 1 := by
    rw [← measure_union_add_inter (Set.Iic (0 : ℝ)) measurableSet_Ici]
    have hu : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iic_union_Ici
    have hi : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := Set.Iic_inter_Ici.trans (Set.Icc_self (0 : ℝ))
    rw [hu, hi, measure_univ, hzero, add_zero]
  rw [← hsym] at hsum
  have hfin : (gaussianReal 0 1) (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
  have h2 := congr_arg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at h2
  linarith

private lemma measurable_empirical (n : ℕ) (α t : ℝ) (μ : Measure ℝ) :
    Measurable (empirical n α t μ) := by
  unfold empirical
  have hsum : Measurable (fun x : Fin n → ℝ =>
      ∑ i : Fin n, if x i ≤ t * (n : ℝ) ^ (-α) then (1 : ℝ) else 0) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite
      (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact (hsum.div_const _ |>.sub measurable_const).const_mul _

private noncomputable def tentFun : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ => max 0 (1 - 2 * |y|),
      continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))⟩
    1
    (fun y1 y2 => by
      change |max (0 : ℝ) (1 - 2 * |y1|) - max 0 (1 - 2 * |y2|)| ≤ 1
      have h1a : (0 : ℝ) ≤ max 0 (1 - 2 * |y1|) := le_max_left _ _
      have h1b : max (0 : ℝ) (1 - 2 * |y1|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg y1])
      have h2a : (0 : ℝ) ≤ max 0 (1 - 2 * |y2|) := le_max_left _ _
      have h2b : max (0 : ℝ) (1 - 2 * |y2|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg y2])
      rw [abs_le]
      constructor <;> linarith)

private lemma disproof_main : ¬ (
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], SmoothLaw μ →
      ∀ α : ℝ, 0 < α →
        ∀ t : ℝ, 0 ≤ t →
          Tendsto (fun n : ℕ => empiricalLaw μ n α t) Filter.atTop
            (𝓝 (brownianMarginal t))) := by
  intro H
  have htend := H (gaussianReal 0 1) smoothLaw_stdGauss 1 (by norm_num) 0 le_rfl
  have hint_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) tentFun
  have hsub : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => by omega : ∀ k : ℕ, k ≤ 2 * k + 1) tendsto_id
  have hcomp := hint_tend.comp hsub
  have hodd_zero : ∀ k : ℕ,
      ∫ y, tentFun y ∂(empiricalLaw (gaussianReal 0 1) (2 * k + 1) 1 0) = 0 := by
    intro k
    change ∫ y, tentFun y ∂((Measure.pi (fun _ : Fin (2 * k + 1) => gaussianReal 0 1)).map
      (empirical (2 * k + 1) 1 0 (gaussianReal 0 1))) = 0
    rw [integral_map (measurable_empirical _ _ _ _).aemeasurable
      tentFun.continuous.aestronglyMeasurable]
    have hpt : ∀ x : Fin (2 * k + 1) → ℝ,
        tentFun (empirical (2 * k + 1) 1 0 (gaussianReal 0 1) x) = 0 := by
      intro x
      change max 0 (1 - 2 * |empirical (2 * k + 1) 1 0 (gaussianReal 0 1) x|) = 0
      apply max_eq_left
      have hge : (1 / 2 : ℝ) ≤ |empirical (2 * k + 1) 1 0 (gaussianReal 0 1) x| := by
        unfold empirical
        simp only [zero_mul, mul_one, stdGauss_Iic_zero]
        have hn_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpow : (((2 * k + 1 : ℕ) : ℝ)) ^ (2 : ℝ) = (((2 * k + 1 : ℕ) : ℝ)) ^ 2 :=
          Real.rpow_two _
        rw [hpow]
        set m : ℕ := (Finset.univ.filter (fun i : Fin (2 * k + 1) => x i ≤ 0)).card
        have hsum_eq : (∑ i : Fin (2 * k + 1), if x i ≤ 0 then (1 : ℝ) else 0) = (m : ℝ) := by
          simp [m, Finset.sum_boole]
        rw [hsum_eq]
        have hdiff : (((2 * k + 1 : ℕ) : ℝ)) ^ 2 * ((m : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - 1 / 2) =
            ((2 * k + 1 : ℕ) : ℝ) * (2 * (m : ℝ) - ((2 * k + 1 : ℕ) : ℝ)) / 2 := by
          field_simp
        rw [hdiff, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hne : (2 * (m : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        have habs_int : (1 : ℤ) ≤ |2 * (m : ℤ) - ((2 * k + 1 : ℕ) : ℤ)| := Int.one_le_abs hne
        have habs_real : (1 : ℝ) ≤ |2 * (m : ℝ) - ((2 * k + 1 : ℕ) : ℝ)| := by
          exact_mod_cast habs_int
        have hn1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
        nlinarith
      linarith
    simp [hpt]
  have hrhs : ∫ y, tentFun y ∂(brownianMarginal 0) = 1 := by
    change ∫ y, tentFun y ∂(gaussianReal 0 (Real.toNNReal 0)) = 1
    simp [gaussianReal_zero_var, tentFun]
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simp only [Function.comp_def, hodd_zero, hrhs] at hcomp
    exact hcomp
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at h01

end OMA.S_mo_187703

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187703.main) := OMA.S_mo_187703.disproof_main
