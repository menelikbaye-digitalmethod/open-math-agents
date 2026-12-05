import Mathlib

/-!
# Can one regularizer reproduce posterior means at two noise levels?

Source: https://arxiv.org/abs/2609.13926
Author: Kang Liu (2026)

Consider Gaussian denoising with a fixed compactly supported probability prior `μ` on
`ℝ^d` and varying noise variance `u > 0`. The Bayes-optimal posterior mean denoiser is
`D_u(y) = (∫ x exp(-‖y - x‖² / (2u)) dμ(x)) / (∫ exp(-‖y - x‖² / (2u)) dμ(x))`.
Given a proper regularizer `R : ℝ^d → EReal`, a point `z` belongs to the proximal map
`Prox_{uR}(y)` when it minimizes `x ↦ ‖y - x‖² / (2u) + R(x)`.

We formalize the affirmative question of whether a fixed prior `μ` (compactly supported
and not a Dirac point mass) admits a single proper regularizer `R` whose proximal map
recovers `D_u(y)` at two distinct positive noise levels `0 < s < t` for all `y`.
-/

namespace OMA.S_arxiv_2609_13926

open MeasureTheory

/-- Posterior mean denoiser at Gaussian noise variance `u > 0` for prior `μ`. -/
noncomputable def posteriorMean {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ x, Real.exp (-‖y - x‖ ^ 2 / (2 * u)) ∂μ)⁻¹ •
    ∫ x, Real.exp (-‖y - x‖ ^ 2 / (2 * u)) • x ∂μ

/-- A regularizer `R : E → EReal` is proper if it never takes `⊥` and is finite somewhere. -/
def IsProper {E : Type*} (R : E → EReal) : Prop :=
  (∀ x, R x ≠ ⊥) ∧ (∃ x, R x ≠ ⊤)

/-- `z` is a proximal minimizer of `x ↦ ‖y - x‖² / (2u) + R(x)`. -/
def IsProxMinimizer {d : ℕ} (R : EuclideanSpace ℝ (Fin d) → EReal) (u : ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d),
    (((‖y - z‖ ^ 2 / (2 * u) : ℝ) : EReal) + R z) ≤
      (((‖y - x‖ ^ 2 / (2 * u) : ℝ) : EReal) + R x)

theorem main : ∀ (d : ℕ) [NeZero d] (μ : Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure μ →
    (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ μ Kᶜ = 0) →
    (∀ x₀ : EuclideanSpace ℝ (Fin d), μ ≠ Measure.dirac x₀) →
    ∀ (s t : ℝ), 0 < s → s < t →
    ∃ R : EuclideanSpace ℝ (Fin d) → EReal, IsProper R ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        IsProxMinimizer R s y (posteriorMean μ s y) ∧
        IsProxMinimizer R t y (posteriorMean μ t y) := by
  sorry

end OMA.S_arxiv_2609_13926
