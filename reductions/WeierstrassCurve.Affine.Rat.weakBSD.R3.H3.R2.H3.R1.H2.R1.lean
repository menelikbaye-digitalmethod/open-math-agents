import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1

open WeierstrassCurve NumberField IsDedekindDomain
-- Kolyvagin's finite-index theorem after Gross–Zagier nonvanishing.
-- exact-bsd:Theorem 2.3 over the rationals; Heegner Euler system over a split quadratic field.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
      ∃ P : E.Point, Finite (E.Point ⧸ Submodule.span ℤ ({P} : Set E.Point))

-- A finite quotient by a cyclic submodule leaves at most one free generator.
def H2 : Prop := ∀ (A : Type) [AddCommGroup A] (P : A),
  Finite (A ⧸ Submodule.span ℤ ({P} : Set A)) → Module.rank ℤ A ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1.H2 := by
  intro hindex hr E _ L hL h0
  obtain ⟨P, hf⟩ := hindex E L hL h0
  exact hr _ P hf

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1
