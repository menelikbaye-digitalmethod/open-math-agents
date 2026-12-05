import OMAStatements.S_mo_419363
import Mathlib

open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_mo_419363.main := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, FiniteDimensional.complete ℂ _,
    ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], fun h => ?_⟩, fun _ _ => mul_eq_one_comm.mp⟩
  simpa [Matrix.mul_fin_two] using congrFun (congrFun h 0) 1
