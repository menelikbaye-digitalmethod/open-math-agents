import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

/-!
# Mordell–Weil rank stratification of the logarithmic-derivative BSD band

Splits the right-hand real logarithmic-derivative band of `R2.H2` over arbitrary number fields
into the three classical Mordell–Weil rank regimes:
- `H1`: rank `0` curves (analytic rank `0` / Gross–Zagier–Kolyvagin–Skinner–Urban regime),
- `H2`: rank `1` curves (analytic rank `1` / Gross–Zagier–Kolyvagin / Yuan–Zhang–Zhang regime),
- `H3`: higher-rank curves (`rank ≥ 2`).
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5

open Filter Topology

/-- The half-unit logarithmic-derivative band for elliptic curves of Mordell–Weil rank 0. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»| ≤ 1 / 2

/-- The half-unit logarithmic-derivative band for elliptic curves of Mordell–Weil rank 1. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - 1| ≤ 1 / 2

/-- The half-unit logarithmic-derivative band for elliptic curves of Mordell–Weil rank at least 2. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» - (Module.finrank ℤ E.Point : ℝ)| ≤ 1 / 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro h0 h1 h2 K _ _ _ E _ L hL
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · have h := h0 K E L hL hr0
    rw [hr0]
    simpa only [Nat.cast_zero, sub_zero] using h
  · by_cases hr1 : Module.finrank ℤ E.Point = 1
    · have h := h1 K E L hL hr1
      rw [hr1]
      simpa only [Nat.cast_one] using h
    · exact h2 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5
