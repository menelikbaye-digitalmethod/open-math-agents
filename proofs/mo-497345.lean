import OMAStatements.S_mo_497345
import Mathlib

-- Disproof for N = 1, Omega = (0,1): xi = x(1-x), w = 1-2x = deriv xi. Integration by parts for
-- absolutely continuous phi makes the left side 0 for every test function, while w < 0 on (1/2,1).
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_497345

open MeasureTheory Set

lemma memLp_of_abs_le_one (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ 1) : MemLp f 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
  refine MemLp.of_bound hf.aestronglyMeasurable 1 ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro x hx
  simpa [Real.norm_eq_abs] using hb x hx

theorem solution : ¬ (∀ w ξ : ℝ → ℝ,
      MemLp w 2 (volume.restrict (Ioo (0:ℝ) 1)) →
      MemLp ξ 2 (volume.restrict (Ioo (0:ℝ) 1)) →
      (∀ φ : ℝ → ℝ, AbsolutelyContinuousOnInterval φ 0 1 →
        MemLp (deriv φ) 2 (volume.restrict (Ioo (0:ℝ) 1)) →
        (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x) →
        0 ≤ (∫ x in (0:ℝ)..1, w x * φ x) + ∫ x in (0:ℝ)..1, ξ x * deriv φ x) →
      ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ w x) := by
  intro h
  let ξ : ℝ → ℝ := fun x => x * (1 - x)
  let w : ℝ → ℝ := fun x => 1 - 2 * x
  have hderiv : ∀ x, deriv ξ x = w x := by
    intro x
    have h1 : HasDerivAt ξ (1 * (1 - x) + x * (0 - 1)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
    rw [h1.deriv]
    simp only [w]
    ring
  have hξc : Continuous ξ := by fun_prop
  have hwc : Continuous w := by fun_prop
  have hξac : AbsolutelyContinuousOnInterval ξ 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    have : ContDiff ℝ 1 ξ := by
      simp only [ξ]
      fun_prop
    exact this.contDiffOn
  have hwL : MemLp w 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
    refine memLp_of_abs_le_one w hwc ?_
    intro x hx
    simp only [w]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hξL : MemLp ξ 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
    refine memLp_of_abs_le_one ξ hξc ?_
    intro x hx
    simp only [ξ]
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  -- integration by parts: the left side is exactly 0 for every admissible phi
  have key := h w ξ hwL hξL (by
    intro φ hφ _ _
    have ibp := hξac.integral_mul_deriv_eq_deriv_mul hφ
    rw [ibp]
    simp only [hderiv]
    simp [ξ])
  -- but w = 1 - 2x is negative on (1/2, 1)
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioo (1/2:ℝ) 1)), 0 ≤ w x :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num)) key
  have h3 : ∀ᵐ x ∂(volume.restrict (Ioo (1/2:ℝ) 1)), x ∈ Ioo (1/2:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have h4 : ∀ᵐ x ∂(volume.restrict (Ioo (1/2:ℝ) 1)), False := by
    filter_upwards [h2, h3] with x hx hx'
    simp only [w] at hx
    linarith [hx'.1]
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h4
  simp at h4
  norm_num at h4

end OMA.P_mo_497345

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497345.main) := OMA.P_mo_497345.solution
