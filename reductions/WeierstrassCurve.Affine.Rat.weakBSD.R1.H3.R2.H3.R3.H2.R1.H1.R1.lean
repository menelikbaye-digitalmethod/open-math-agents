import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1

/-! Separate the two residual cases in the pointwise 2-converse. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1

/-- Pointwise 2-converse for curves with rational two-torsion, Theorem 7.13. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c ≤ 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ)

/-- Pointwise 2-converse for curves with irreducible two-torsion, Theorem 9.1. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (∀ P : E.Point, (2 : ℕ) • P = 0 → P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c ≤ 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ)

/-- Gross–Zagier and Kolyvagin give rank equality and finite Sha at analytic
rank zero or one, as used in Lemma 2.1 of the 2-converse manuscript. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) →
      Module.finrank ℤ E.Point = r ∧ Finite E.tateShafarevich

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1.H1 := by
  intro htorsion hirreducible hgzk E _ L hL
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  change c ≤ 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ) ∧
    Module.finrank ℤ E.Point = c ∧ Finite E.tateShafarevich
  intro hc
  have ho : meromorphicOrderAt L 1 = (c : WithTop ℤ) := by
    by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact htorsion E L hL ht hc
    · apply hirreducible E L hL _ hc
      intro P hP
      by_contra hn
      exact ht ⟨P, hn, hP⟩
  exact ⟨ho, hgzk E L c hL hc ho⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1
