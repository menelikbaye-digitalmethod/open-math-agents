import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1

-- exact-bsd:Theorem 2.3 (Gross–Zagier–Kolyvagin), rank-zero case and Mordell–Weil.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    Finite E.Point

-- A finite abelian group has the following integral bound.
def H2 : Prop := ∀ (A : Type) [AddCommGroup A] [Finite A], Module.rank ℤ A = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1.H1 := by
  intro hg ha E _ L hL h0
  haveI := hg E L hL h0
  exact ha E.Point

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1
