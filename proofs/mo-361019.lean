import OMAStatements.S_mo_361019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [OMA.S_mo_361019.jacobian, map_add, MvPolynomial.pderiv_X,
    MvPolynomial.pderiv_C, Derivation.leibniz_pow, Derivation.leibniz, Pi.single_apply]
  simp
  ring

