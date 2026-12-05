import Mathlib
/-! # Assumptions for uniform measure of SDE on manifolds
https://mathoverflow.net/questions/463199

Weak-generator formulation for a closed manifold. `vol` is normalized Riemannian volume,
`test` selects the smooth real tests, `D f t` is the directional derivative along b(t),
and `L` is the Laplace-Beltrami operator. `brown` is the integrated closed-manifold
Green identity with constant test 1. The two forward-equation hypotheses are the law
identity and well-posedness (standard for smooth coefficients). The right hand side
is zero distributional divergence relative to volume, at each nonnegative time.
-/
namespace OMA.S_mo_463199
open MeasureTheory Set Filter

def Forward {M : Type*} [MeasurableSpace M] (test : (M → ℝ) → Prop)
    (D : (M → ℝ) → ℝ → M → ℝ) (L : (M → ℝ) → M → ℝ) (c : ℝ)
    (μ : ℝ → Measure M) : Prop :=
  ∀ f, test f → ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
    (fun s => ∫ x, f x ∂μ s)
    (-(∫ x, D f t x ∂μ t) + c * ∫ x, L f x ∂μ t) (Ici 0) t

theorem main : ∀ {M : Type*} [MeasurableSpace M] (vol : Measure M) [IsProbabilityMeasure vol]
    (test : (M → ℝ) → Prop) (D : (M → ℝ) → ℝ → M → ℝ) (L : (M → ℝ) → M → ℝ)
    (σ : ℝ) (law : ℝ → Measure M),
    (∀ f, test f → ∫ x, L f x ∂vol = 0) →
    law 0 = vol → Forward test D L (σ ^ 4 / 2) law →
    (∀ ν : ℝ → Measure M, (∀ t ∈ Ici (0 : ℝ), IsProbabilityMeasure (ν t)) →
      ν 0 = vol → Forward test D L (σ ^ 4 / 2) ν → ∀ t ∈ Ici (0 : ℝ), ν t = law t) →
    ((∀ t ∈ Ici (0 : ℝ), law t = vol) ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ f, test f → ∫ x, D f t x ∂vol = 0) := by sorry
end OMA.S_mo_463199
