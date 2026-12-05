import OMAStatements.S_mo_239951
import Mathlib

open OMA.S_mo_239951
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239951.main) := by
  intro h
  let G : SimpleGraph (Fin 10) := { Adj i j := i.1%2 ≠ j.1%2 }
  have d : ∀ i, G.degree i = 5 := by decide
  have := h _ G (by decide) (-2/3) ((-1)^·.1)
    (fun e => by simpa using congrFun e 0) (by
      ext i
      fin_cases i <;> norm_num [Fin.succ,transition,d,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,G])
  norm_num at this
