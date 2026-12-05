import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2
--
-- Splits the parity claim (analytic order and Mordell-Weil rank agree mod 2) into its
-- two residue cases, each a standalone half-parity conjecture:
-- H1: even analytic order forces even algebraic rank.
-- H2: odd analytic order forces odd algebraic rank.
-- main: every integer residue mod 2 is 0 or 1, so the two halves rejoin to full parity.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = 0 → (Module.finrank ℤ E.Point : ℤ) % 2 = 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
      m % 2 = 1 → (Module.finrank ℤ E.Point : ℤ) % 2 = 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm
  have hm01 : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm01 with h | h
  · have hr := h1 K E L hL m hm h
    omega
  · have hr := h2 K E L hL m hm h
    omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1
