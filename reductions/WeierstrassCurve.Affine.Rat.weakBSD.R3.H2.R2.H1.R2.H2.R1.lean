import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1

-- exact-bsd:Theorem 2.3 (Gross–Zagier–Kolyvagin), rank-zero case and Mordell–Weil.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    Finite E.Point

-- A finite abelian group has the following integral bound.
def H2 : Prop := ∀ (A : Type) [AddCommGroup A] [Finite A], ∃ B : ℕ, ∀ n : ℕ,
    Nonempty ((A ⧸ (nsmulAddMonoidHom (α := A) (2^n)).range) ↪ Fin B)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2.H2 := by
  intro hg ha E _ L _ hL h0
  haveI := hg E L hL h0
  obtain ⟨B, hB⟩ := ha E.Point
  exact ⟨B, hB⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R1
