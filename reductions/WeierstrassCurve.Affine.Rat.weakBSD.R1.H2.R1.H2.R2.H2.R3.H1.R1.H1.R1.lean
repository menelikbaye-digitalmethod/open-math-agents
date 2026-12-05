import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1
import Mathlib

open Filter WeierstrassCurve
open scoped Topology
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R1

-- two-primary:Lemma 2.1; completed L-function functional equation
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let r := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z

-- standard: parity of the first nonzero Taylor coefficient
def H2 : Prop :=
  ∀ (G : ℂ → ℂ) (r a : ℕ), AnalyticAt ℂ G 1 →
    meromorphicOrderAt G 1 = (a : WithTop ℤ) →
    (∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z) → r % 2 = a % 2

-- standard: modularity and nonzero Dirichlet series
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = (a : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1.H1 := by
  intro hsign htaylor hex E _
  obtain ⟨L, a, hL, ha⟩ := hex E
  obtain ⟨G, hg, ho, he⟩ := hsign E L hL
  exact ⟨L, a, hL, ha, (htaylor G _ a hg (ho.trans ha) he).symm⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R1
