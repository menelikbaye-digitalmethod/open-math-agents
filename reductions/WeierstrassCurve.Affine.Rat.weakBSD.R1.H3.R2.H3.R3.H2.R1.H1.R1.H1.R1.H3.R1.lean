import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H3
-- Credit: @theopavlove

/-! Separate the rank and divisible-Sha contributions to corank one.
The two arithmetic inputs use the two distinct conclusions of the classical
analytic-rank-zero theorem. Only a bounded exponent, not full Sha finiteness,
is needed in the rank-zero branch. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H3_R1

open Filter WeierstrassCurve
open scoped Topology

/-- The Mordell–Weil rank-one case of central vanishing. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L A : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L →
  (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
  Module.finrank ℤ E.Point = 1 →
  AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 = 0

/-- At rank zero and nonzero central value, the dyadic Sha has bounded exponent. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L A : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L →
  (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
  Module.finrank ℤ E.Point = 0 →
  AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L → A 1 ≠ 0 →
  ∃ m : ℕ, ∀ x : E.tateShafarevich,
    (∃ j : ℕ, (2 ^ j : ℕ) • x = 0) → (2 ^ m : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H3 := by
  intro hrank hsha E _ L hL hP V c hc A hA hagree
  change Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) = 1 at hc
  by_cases hr : Module.finrank ℤ E.Point = 0
  · by_contra hne
    obtain ⟨m, hm⟩ := hsha E L A hL hP hr hA hagree hne
    have hz (x : V) : x.val = 0 := by
      obtain ⟨y, hy⟩ := x.property.2 m
      have hpow : (2 ^ (m + 1) : ℕ) • y = 0 := by
        rw [pow_succ, mul_nsmul, hy]
        exact x.property.1
      exact hy.symm.trans (hm y ⟨m + 1, hpow⟩)
    let z : V := ⟨0, by exact ⟨nsmul_zero _, fun j ↦ ⟨0, nsmul_zero _⟩⟩⟩
    let : Unique V := ⟨⟨z⟩, fun x ↦ Subtype.ext (hz x)⟩
    simp [hr] at hc
  · have hr' : Module.finrank ℤ E.Point = 1 := by omega
    exact hrank E L A hL hP hr' hA hagree

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H3_R1
