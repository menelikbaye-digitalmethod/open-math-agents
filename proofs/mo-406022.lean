import OMAStatements.S_mo_406022
import Mathlib
open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_406022.main := by
  intro A _ _ H K _ _ _ _ _ _ _ v φ hm hs
  let p : A →ₗ[ℂ] (H →L[ℂ] K) := ((compL ℂ H H K v.toContinuousLinearMap).toLinearMap).comp φ
  have hp (a : A) : p a = v.toContinuousLinearMap.comp (φ a) := rfl
  have hv (x : H) : adjoint v.toContinuousLinearMap (v x) = x := congrArg (fun t : H →L[ℂ] H => t x) v.adjoint_comp_self
  have hc (b c : A) : φ (star b * c) = (adjoint (p b)).comp (p c) := by
    rw [hm, hs, star_eq_adjoint, hp, hp, adjoint_comp]
    ext x
    simp only [ContinuousLinearMap.mul_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap, hv]
  refine ⟨p, ?_, hc⟩
  intro a b c
  rw [← hc, mul_assoc, hp, hp a, hm a (star b * c), ContinuousLinearMap.mul_def]
  rfl
