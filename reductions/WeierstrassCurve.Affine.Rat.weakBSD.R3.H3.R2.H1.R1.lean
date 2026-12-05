import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1

-- exact-bsd:Theorem 2.3, Gross–Zagier–Kolyvagin at a simple central zero.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
  Module.finrank ℤ E.Point = 1

-- A positive integral rank forces an element of infinite order.
def H2 : Prop := ∀ (A : Type) [AddCommGroup A], Module.finrank ℤ A ≠ 0 →
  ∃ a : A, ∀ n : ℕ, n ≠ 0 → n • a ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H1 := by
  intro hr ha E _ L hL h1
  apply ha E.Point
  rw [hr E L hL h1]
  decide

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1
