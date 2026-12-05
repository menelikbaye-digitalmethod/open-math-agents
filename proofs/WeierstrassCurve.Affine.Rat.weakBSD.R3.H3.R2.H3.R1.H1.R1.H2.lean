import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1.R1
-- Credit: @goncalomsdias

/-! A finite abelian group has rank zero over `ℤ`: every element is killed by the order of the
group, which is a nonzero integer. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1.H2 := by
  intro A _ _
  rw [rank_eq_zero_iff]
  intro x
  have hpos : 0 < Nat.card A := Nat.card_pos
  refine ⟨(Nat.card A : ℤ), by exact_mod_cast hpos.ne', ?_⟩
  rw [natCast_zsmul]
  exact card_nsmul_eq_zero'
