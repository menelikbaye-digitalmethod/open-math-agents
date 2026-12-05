import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2
-- Credit: @LiJiaHua1024
--
-- Splits the coarse right-hand real logarithmic-derivative estimate of R2.H2 into three
-- independent ingredients:
-- H1: Eventual non-vanishing of the meromorphic continuation L on a right punctured neighborhood
--     of 1 (provable via non-vanishing of the Euler product on Re s > 3/2 and isolated zeros).
-- H2: Eventual lower bound rk(E/K) - 1/2 ≤ Re((x - 1) * logDeriv L x) as x → 1⁺ (rk ≤ ord).
-- H3: Eventual upper bound Re((x - 1) * logDeriv L x) ≤ rk(E/K) + 1/2 as x → 1⁺ (ord ≤ rk).
-- main: Intersects the three eventual filters on 𝓝[>] 1 and converts to frequent occurrence
-- since 𝓝[>] (1 : ℝ) is nontrivial.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4

open Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» ≤ (Module.finrank ℤ E.Point : ℝ) + 1 / 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - (Module.finrank ℤ E.Point : ℝ)| ≤ 1 / 2 := by
    filter_upwards [h1 K E L hL, h2 K E L hL, h3 K E L hL] with x hne hlo hhi
    refine ⟨hne, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith
    · linarith
  exact hev.frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4
