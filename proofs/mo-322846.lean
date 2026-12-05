import OMAStatements.S_mo_322846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322846.main := by
  have h : ∀ f : Fin 3 → Fin 3,
      Matrix.det (fun i j : Fin 3 => if f i = j then (1 : ℤ) else 0) =
      Matrix.det (Matrix.of (fun i j : Fin 3 => if f i = j then (1 : ℤ) else 0)) := fun f => rfl
  simp only [h, Matrix.det_fin_three, Matrix.of_apply]
  decide +kernel
