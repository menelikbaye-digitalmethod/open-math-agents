import OMAStatements.S_mo_363929
import Mathlib

open OMA.S_mo_363929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363929.main) := by
  intro h
  have hd : Disjoint (S (-11) 9 5) (S (-11) 9 7) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, y, h1, rfl⟩ ⟨x', y', h2, h3⟩
    revert x y h1 x' y' h2 h3
    decide
  have := h (-11) 9 (by norm_num) 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hd 0 3 (by norm_num)
  norm_num at this
