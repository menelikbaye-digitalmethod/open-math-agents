import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3

/-! Separate the low-Selmer-corank case of the BSD rank equality. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1

/-- Low-corank 2-converse, with the corank expressed as the sum of the point rank
and the corank of divisible 2-primary Tate–Shafarevich torsion. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    c ≤ 1 → meromorphicOrderAt L 1 = (c : WithTop ℤ) ∧
      Module.finrank ℤ E.Point = c ∧ Finite E.tateShafarevich

/-- Rank equality in the complementary range of 2-primary Selmer corank. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3.H2 := by
  intro hlow hhigh E _ L hL
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let c := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  by_cases hc : c ≤ 1
  · obtain ⟨ho, hr, _⟩ := hlow E L hL hc
    exact ho.trans (congrArg (fun n : ℕ ↦ (n : WithTop ℤ)) hr.symm)
  · exact hhigh E L hL (show 2 ≤ c by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1
