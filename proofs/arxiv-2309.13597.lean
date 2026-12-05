import OMAStatements.S_arxiv_2309_13597
import Mathlib

namespace OMA.S_arxiv_2309_13597

private lemma main_proof :
    ∀ α : ℝ, 1 / 2 < α → α < 1 →
      (∀ T : ℝ, 0 < T → ∀ p : ℝ, 2 < p → p < (1 - α)⁻¹ →
        MeasureTheory.MemLp (k2 α) (ENNReal.ofReal p)
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T))) ∧
      (∀ a : ℝ, 0 ≤ a →
        ∫ ξ in (0 : ℝ)..a, |k2 α ξ| ^ 2 = a ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1))) := by
  intro α hα1 hα2
  have hGpos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · intro T hT p hp2 hp_lt
    have hp0 : 0 < p := by linarith
    have hp_ne : ENNReal.ofReal p ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hexp_gt : -1 < (α - 1) * p := by
      have h1m : 0 < 1 - α := by linarith
      have hmul := mul_lt_mul_of_pos_left hp_lt h1m
      rw [mul_inv_cancel₀ h1m.ne'] at hmul
      linarith
    have hint_rpow : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ ((α - 1) * p))
        (Set.Ioo (0 : ℝ) T) MeasureTheory.volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := T) hexp_gt
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le] at hi
      exact hi
    have hmeas : MeasureTheory.AEStronglyMeasurable (k2 α)
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)) := by
      have hm : Measurable (k2 α) :=
        (measurable_id.pow_const (α - 1)).div_const (Real.Gamma α)
      exact hm.aestronglyMeasurable
    rw [← MeasureTheory.integrable_norm_rpow_iff hmeas hp_ne hp_top]
    rw [ENNReal.toReal_ofReal hp0.le]
    have hae : (fun t : ℝ => ‖k2 α t‖ ^ p) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T)]
        (fun t : ℝ => (Real.Gamma α)⁻¹ ^ p * t ^ ((α - 1) * p)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have hk_nn : 0 ≤ k2 α t := by
        unfold k2
        exact div_nonneg (Real.rpow_nonneg ht0.le _) hGpos.le
      rw [Real.norm_eq_abs, abs_of_nonneg hk_nn, k2, div_eq_inv_mul,
        Real.mul_rpow (inv_nonneg.mpr hGpos.le) (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_mul ht0.le]
    exact (hint_rpow.const_mul ((Real.Gamma α)⁻¹ ^ p)).congr hae.symm
  · intro a ha
    have hcongr : ∫ ξ in (0 : ℝ)..a, |k2 α ξ| ^ 2 =
        ∫ ξ in (0 : ℝ)..a, (Real.Gamma α ^ 2)⁻¹ * ξ ^ (2 * α - 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun ξ hmem => ?_
      rw [Set.uIoc_of_le ha] at hmem
      have hξ0 : 0 < ξ := hmem.1
      rw [sq_abs, k2, div_pow, ← Real.rpow_natCast (ξ ^ (α - 1)) 2,
        ← Real.rpow_mul hξ0.le]
      push_cast
      have hexp : (α - 1) * 2 = 2 * α - 2 := by ring
      rw [hexp, div_eq_inv_mul]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < 2 * α - 2))]
    have hexp1 : 2 * α - 2 + 1 = 2 * α - 1 := by ring
    rw [hexp1, Real.zero_rpow (by linarith : 2 * α - 1 ≠ 0), sub_zero]
    field_simp [hGpos.ne', (show 2 * α - 1 ≠ 0 by linarith)]

end OMA.S_arxiv_2309_13597

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13597.main := OMA.S_arxiv_2309_13597.main_proof
