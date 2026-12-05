import OMAStatements.S_mo_319946
import Mathlib

namespace OMA.D319946

noncomputable def qf (v : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ ^ 2 / 2 - inner ℝ x v

theorem qf_conj (v : EuclideanSpace ℝ (Fin 1)) :
    OMA.S_mo_319946.fenchelConjugate (qf v) = fun y => ‖y + v‖ ^ 2 / 2 := by
  funext y
  unfold OMA.S_mo_319946.fenchelConjugate
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨y + v, ?_⟩
    simp only [qf]
    have key : inner ℝ (y + v) y + inner ℝ (y + v) v = ‖y + v‖ ^ 2 := by
      rw [← inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  · rintro _ ⟨x, rfl⟩
    simp only [qf]
    have h1 := norm_sub_sq_real x (y + v)
    rw [inner_add_right] at h1
    nlinarith [sq_nonneg ‖x - (y + v)‖]

theorem qf_unif (v : EuclideanSpace ℝ (Fin 1)) :
    OMA.S_mo_319946.IsUniformlyConvex (2 : ℝ) 1 (qf v) := by
  intro x x' α _
  simp only [qf]
  rw [show ‖x - x'‖ ^ (2 : ℝ) = ‖x - x'‖ ^ (2 : ℕ) by norm_cast]
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_add_left,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, RCLike.conj_to_real]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  apply le_of_eq
  ring

theorem qf_grad (v : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) => ‖y + v‖ ^ 2 / 2) 0 = v := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => ‖y + v‖ ^ 2) _ 0 :=
    ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))).add_const v).norm_sq
  have h := HasFDerivAt.const_smul h0 (1 / 2 : ℝ)
  have hf : (fun y : EuclideanSpace ℝ (Fin 1) => ‖y + v‖ ^ 2 / 2) =
      (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 1) => ‖y + v‖ ^ 2 := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf]
  refine h.congr_fderiv ?_
  ext z
  simp only [InnerProductSpace.toDual_apply_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id,
    zero_add, smul_eq_mul, nsmul_eq_mul]
  rw [real_inner_comm]
  ring

end OMA.D319946

open OMA.D319946 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, hc, H⟩ := h 1 2 1 (by norm_num) one_pos
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have := H (qf 0) (qf v) 1 (qf_unif 0) (qf_unif v) one_pos (by
    intro x
    simp only [qf, inner_zero_right, sub_zero, one_mul]
    rw [sub_sub_cancel]
    calc |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
      _ = ‖x‖ := by rw [hv, mul_one]) 0
  rw [qf_conj, qf_conj, qf_grad, qf_grad] at this
  simp [hv] at this
  linarith
