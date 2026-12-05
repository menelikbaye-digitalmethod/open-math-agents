import OMAStatements.S_mo_45578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_45578.main := by
  intro X Y f _ _
  exact (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono (f := f)).mpr ⟨inferInstance, inferInstance⟩
