import OMAStatements.S_mo_161529
import Mathlib

open GromovHausdorff

theorem OMA.solution : type_of% @OMA.S_mo_161529.main := by
  exact ⟨GHSpace, inferInstance, inferInstance, inferInstance, @toGHSpace,
    fun y => ⟨y.Rep, inferInstance, inferInstance, inferInstance, y.toGHSpace_rep⟩,
    fun _ _ => ⟨rfl, toGHSpace_eq_toGHSpace_iff_isometryEquiv⟩⟩
