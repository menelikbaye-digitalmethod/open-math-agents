import OMAStatements.S_mo_348478
import Mathlib
open OMA.S_mo_348478
theorem OMA.solution : type_of% @OMA.S_mo_348478.main := by
  constructor
  · intro L n
    have h : ‖(fourier n : C(UnitAddCircle, ℂ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 (fun x => by rw [fourier_apply]; exact le_of_eq (Circle.norm_coe _))
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg L)).trans_eq (mul_one _))
  · intro L M h
    apply ContinuousLinearMap.ext_on (s := Set.range (fourier (T := 1)))
    · rw [dense_iff_closure_eq]
      change ((Submodule.span ℂ (Set.range (fourier (T := 1)))).topologicalClosure : Set C(UnitAddCircle, ℂ)) = _
      rw [span_fourier_closure_eq_top]
      rfl
    · rintro _ ⟨n, rfl⟩
      exact congrFun h n
