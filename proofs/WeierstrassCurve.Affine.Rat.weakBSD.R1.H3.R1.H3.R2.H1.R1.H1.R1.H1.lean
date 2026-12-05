import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1_H1_R1
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! The finitely generated abelian unit group has finite quotient by squares. -/

open NumberField

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro K _ _
  letI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  exact Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 K)ˣ (n := 2) (by decide))
