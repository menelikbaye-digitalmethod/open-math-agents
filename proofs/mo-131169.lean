import OMAStatements.S_mo_131169
import Mathlib
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
theorem OMA.solution : type_of% @OMA.S_mo_131169.main := by
  intro C _ _ _ _ _ _ _ t n hn e X hle hge
  haveI : t.IsLE ((shiftFunctor C n).obj X) (-n) := t.isLE_shift X 0 n (-n)
  haveI : t.IsLE X (-n) := t.isLE_of_iso (e.app X) (-n)
  exact (IsZero.iff_id_eq_zero X).2 (t.zero (𝟙 X) (-n) 0 (by omega))
