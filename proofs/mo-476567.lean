import OMAStatements.S_mo_476567
import Mathlib

open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476567.main) := by
  intro h
  have hi : Set.InjOn (fun x : ℝ => fun _ : Fin 1 => dist (0 : ℝ) x) (Set.Ici 0) := by
    intro x hx y hy he
    have he' := congrFun he (0 : Fin 1)
    simpa [Real.dist_eq, abs_of_nonneg (Set.mem_Ici.mp hx), abs_of_nonneg (Set.mem_Ici.mp hy)] using he'
  have bad := h ℝ ℝ (Set.Ici 0) 1 (fun _ => 0) hi
  simpa using bad
