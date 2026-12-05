import OMAStatements.S_mo_485603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485603.main := by
  intro f hf ⟨C, hC⟩ z w
  exact hf.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩) z w
