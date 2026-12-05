import OMAStatements.S_mo_357671
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_357671.main := by
  refine fun q hq x y h => ⟨fun f => hq ?_⟩
  have := congrArg f h
  simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact mul_left_cancel₀ (mul_ne_zero (x.isUnit.map f).ne_zero (y.isUnit.map f).ne_zero) (by linear_combination -this)
