import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1

/-- The 2∞-Selmer parity theorem, using the Mordell–Weil rank plus the
corank contribution from the persistent 2-torsion in Sha. Over ℚ the
analytic parity is the sign in the functional equation of the modular L-series. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = r % 2

/-- The divisible Sha correction has even dimension. This only needs its
parity, not the vanishing of the divisible subgroup. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x}
    Even (Nat.log 2 (Nat.card V))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1.H1 := by
  intro selmer sha E _ L r hL hr ho
  have hs := selmer E L r hL hr ho
  obtain ⟨b, hb⟩ := sha E
  dsimp only at hs hb
  rw [hb] at hs
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H1_R1
