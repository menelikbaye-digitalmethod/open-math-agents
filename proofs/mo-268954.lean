import OMAStatements.S_mo_268954
import Mathlib

namespace Aux268954

open MeasureTheory Set

lemma weight_integrable (q t : ℝ) (hq : 0 < q + 1) (ht : 0 < t) :
    IntervalIntegrable (fun r : ℝ => (t ^ 2 - r ^ 2) ^ q * r) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  refine intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun r : ℝ => -((t ^ 2 - r ^ 2) ^ (q + 1) / (2 * (q + 1)))) ?_ ?_ ?_
  · apply Continuous.continuousOn
    have : Continuous fun r : ℝ => (t ^ 2 - r ^ 2) ^ (q + 1) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hq.le)
    fun_prop
  · intro x hx
    have hpos : 0 < t ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun r : ℝ => t ^ 2 - r ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_sub (t ^ 2)
      simpa using this
    have h2 := h1.rpow_const (p := q + 1) (Or.inl hpos.ne')
    have h3 := (h2.div_const (2 * (q + 1))).neg
    refine HasDerivAt.congr_deriv h3 ?_
    rw [add_sub_cancel_right]
    field_simp
  · intro x hx
    have hpos : 0 < t ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_nonneg (Real.rpow_nonneg hpos.le _) hx.1.le

end Aux268954

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_268954.main := by
  intro m hm D hD _ P hP φ hφ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD P hP
  have hcont : ContinuousOn φ D := (hφ 0).continuousOn
  have hcb : Metric.closedBall P (δ / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨B, hB⟩ := (isCompact_closedBall P (δ / 2)).exists_bound_of_continuousOn
    (hcont.mono hcb)
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere with hμ
  set C : ℝ := |1 / OMA.S_mo_268954.omega m| * (B * μ.real univ) with hC
  have hQ : ∀ r : ℝ, 0 ≤ r → r ≤ δ / 2 → ‖OMA.S_mo_268954.Q φ P r‖ ≤ C := by
    intro r hr0 hr
    unfold OMA.S_mo_268954.Q
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun β => ?_)
    apply hB
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hβ : ‖(β : EuclideanSpace ℝ (Fin m))‖ = 1 := by
      simp
    rw [hβ, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hQ 0 le_rfl (by linarith))
  refine Asymptotics.IsBigO.of_bound (1 / ((m - 2).factorial : ℝ) * C) ?_
  have hmem : Ioo (0 : ℝ) (δ / 2) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with t ht
  have hq : (0 : ℝ) < ((m : ℝ) - 3) / 2 + 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hint := Aux268954.weight_integrable (((m : ℝ) - 3) / 2) t hq ht.1
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r := by
    refine intervalIntegral.integral_nonneg ht.1.le fun u hu => ?_
    have : 0 ≤ t ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    exact mul_nonneg (Real.rpow_nonneg this _) hu.1
  have hmain : ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r *
      OMA.S_mo_268954.Q φ P r‖ ≤
      ∫ r in (0 : ℝ)..t, C * ((t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1.le
      (Filter.Eventually.of_forall fun r hr => ?_) (hint.const_mul C)
    have h0 : 0 ≤ t ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hw : 0 ≤ (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r :=
      mul_nonneg (Real.rpow_nonneg h0 _) hr.1.le
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw, mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ r hr.1.le (hr.2.trans ht.2.le)) hw
  rw [intervalIntegral.integral_const_mul] at hmain
  unfold OMA.S_mo_268954.v
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs
    (∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r), abs_of_nonneg hnn]
  have hf : (0 : ℝ) ≤ 1 / ((m - 2).factorial : ℝ) := by positivity
  rw [abs_of_nonneg hf, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain hf
