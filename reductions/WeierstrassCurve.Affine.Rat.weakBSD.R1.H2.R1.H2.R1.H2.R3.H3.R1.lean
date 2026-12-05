import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H3.R1
-- Credit: @LiJiaHua1024

/-!
Splits the higher-order weak BSD rank lower bound into three classical
arithmetic components:
1. Mordell-Weil finite generation of the rational points group.
2. Construction of `a` linearly independent rational points for even
   analytic rank `a ≥ 2` (global root number `+1`).
3. Construction of `a` linearly independent rational points for odd
   analytic rank `a ≥ 3` (global root number `-1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1

open WeierstrassCurve

/-- Mordell-Weil theorem: the group of rational points of any elliptic curve
over `ℚ` is finitely generated as a `ℤ`-module. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Existence of `a` linearly independent rational points in the even
higher-order analytic rank regime (`a ≥ 2`, even). -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  2 ≤ a → Even a → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

/-- Existence of `a` linearly independent rational points in the odd
higher-order analytic rank regime (`a ≥ 3`, odd). -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  3 ≤ a → Odd a → ∃ v : Fin a → E.Point, LinearIndependent ℤ v

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H3 := by
  intro hmw heven_pt hodd_pt E hE L a hL ha ha2
  haveI : Module.Finite ℤ E.Point := hmw E
  rcases Nat.even_or_odd a with heven | hodd
  · obtain ⟨v, hv⟩ := heven_pt E L a hL ha ha2 heven
    simpa [Fintype.card_fin] using hv.fintype_card_le_finrank
  · have ha3 : 3 ≤ a := by
      rcases hodd with ⟨k, rfl⟩
      omega
    obtain ⟨v, hv⟩ := hodd_pt E L a hL ha ha3 hodd
    simpa [Fintype.card_fin] using hv.fintype_card_le_finrank

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H3_R1
