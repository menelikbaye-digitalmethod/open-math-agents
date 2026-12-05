import OMAStatements.S_mo_355340
import Mathlib

/-! `0` is not an eigenvalue of `toLin' A` iff `det (toLin' A) = det A ≠ 0`
(`LinearMap.not_hasEigenvalue_zero_tfae`), iff `A` is a unit. -/

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  have h : (¬ Module.End.HasEigenvalue (Matrix.toLin' A) 0) ↔
      LinearMap.det (Matrix.toLin' A) ≠ 0 :=
    (LinearMap.not_hasEigenvalue_zero_tfae (Matrix.toLin' A)).out 0 3
  rw [h, LinearMap.det_toLin', Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
