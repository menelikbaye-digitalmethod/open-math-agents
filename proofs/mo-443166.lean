import OMAStatements.S_mo_443166
import Mathlib

open OMA.S_mo_443166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443166.main) := by
  rintro ⟨F, liftDual, h, sep⟩
  have same : proj (-(1 : ℝ)) = proj 1 := by simp [proj]
  have bad := sep (proj 0) (proj 1) (by
    intro f
    have hp := h f 1
    have hm := h f (-1)
    rw [same] at hm
    have hz := h f 0
    simp [averaged] at hp hm hz
    linarith)
  have := congrArg Subtype.val bad
  norm_num [proj] at this
