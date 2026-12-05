import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1
import Mathlib.Analysis.Analytic.Order

/-! Separate regularity, root-number parity, and even and odd nonvanishing at the center. -/

open Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1

/-- Modularity supplies a holomorphic representative near the center. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 1 ∧ A =ᶠ[𝓝[≠] (1 : ℂ)] L

/-- Even central nonvanishing, Proposition 7.4 of the 2-converse manuscript. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c = 0 → ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 ≠ 0

/-- At corank one the parity theorem and the functional equation force central vanishing. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c = 1 → ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 = 0

/-- Odd first-derivative nonvanishing from Propositions 7.7 and 7.12. -/
def H4 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c = 1 → ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → deriv A 1 ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1.H1 := by
  intro hrep heven hparity hodd E _ L hL hP
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  change c ≤ 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ)
  intro hc
  obtain ⟨A, ha, hagree⟩ := hrep E L hL
  rw [← meromorphicOrderAt_congr hagree, ha.meromorphicOrderAt_eq]
  have hr : c = 0 ∨ c = 1 := by omega
  rcases hr with hzero | hone
  · have hz := heven E L hL hP hzero A ha hagree
    simp [hzero, ha.analyticOrderAt_eq_zero.mpr hz]
  · have hz := hparity E L hL hP hone A ha hagree
    have hderiv := hodd E L hL hP hone A ha hagree
    simp [hone, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hderiv]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
