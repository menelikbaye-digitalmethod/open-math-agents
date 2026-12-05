import OMAStatements.S_mo_150462
import Mathlib
open OMA.S_mo_150462
theorem OMA.solution : type_of% @OMA.S_mo_150462.main := by
  intro L _ _ _ _ H _ hH
  refine ⟨LieModule.toEnd ℂ L L, lie_self, fun z x y => leibniz_lie z x y, ?_⟩
  intro h
  apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := L)
  constructor
  intro x y
  exact congrArg (fun F : L →ₗ[ℂ] L →ₗ[ℂ] L => F x y) h
