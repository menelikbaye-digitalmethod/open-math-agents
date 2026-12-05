import OMAStatements.S_mo_282634
import Mathlib
open OMA.S_mo_282634

theorem OMA.solution : type_of% @OMA.S_mo_282634.main := by
  intro k _ ⟨f, h⟩
  let e : Alcove k := ⟨1, 0, 0, 1, one_mul 1⟩
  let u : Alcove k := ⟨1, 1, 0, 1, one_mul 1⟩
  have eqv : vertex e = vertex u := (h e).symm.trans (h u)
  have hij := congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) k => m.val 0 1) eqv
  exact zero_ne_one (show (0 : k) = 1 from hij)
