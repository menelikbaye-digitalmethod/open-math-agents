import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Analytic Order-0/1 Reformulation of Kolyvagin Finiteness (`Rat.weakBSD`)

Eliminates `meromorphicOrderAt` and `WithTop ℤ` from the analytic-rank-at-most-one
finiteness hypothesis `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H1`:
whenever a meromorphic continuation `L` of `E` has `meromorphicOrderAt L 1 = 0` or `1`,
it agrees on a punctured neighborhood `𝓝[≠] 1` with an analytic function `g` at `1`
satisfying `g 1 ≠ 0 ∨ (g 1 = 0 ∧ deriv g 1 ≠ 0)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1

open scoped Topology

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ (L g : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      AnalyticAt ℂ g 1 ∧ (∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z) ∧
      (g 1 ≠ 0 ∨ (g 1 = 0 ∧ deriv g 1 ≠ 0))) →
    Finite E.tateShafarevich) →
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    Finite E.tateShafarevich)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ (L g : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      AnalyticAt ℂ g 1 ∧ (∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z) ∧
      (g 1 ≠ 0 ∨ (g 1 = 0 ∧ deriv g 1 ≠ 0))) →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1
