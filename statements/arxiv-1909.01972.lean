import Mathlib

/-!
# The zero-average Green kernel and field

Angelo Abächerli and Jiří Černý, *Level-set percolation of the Gaussian free
field on regular graphs II: Finite expanders*, Section 1.2 following
equation (1.18).
https://arxiv.org/abs/1909.01972

For the continuous-time walk on a finite regular graph, the transition
kernel is doubly stochastic. Subtracting its uniform stationary law
before integrating gives a Green kernel with zero row and column sums.
A centered field with this covariance consequently has zero spatial
average almost surely. Only the second moments of the field are needed.
-/

namespace OMA.S_arxiv_1909_01972

open MeasureTheory

noncomputable def green {V : Type*} [Fintype V]
    (P : ℝ → V → V → ℝ) (x y : V) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), P t x y - (Fintype.card V : ℝ)⁻¹

theorem main : ∀ (V Ω : Type*) [Fintype V] [Nonempty V] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ℝ → V → V → ℝ) (φ : V → Ω → ℝ),
    (∀ t x, ∑ y, P t x y = 1) →
    (∀ t y, ∑ x, P t x y = 1) →
    (∀ x y, IntegrableOn (fun t => P t x y - (Fintype.card V : ℝ)⁻¹) (Set.Ioi 0)) →
    (∀ x y, Integrable (fun ω => φ x ω * φ y ω) μ) →
    (∀ x y, ∫ ω, φ x ω * φ y ω ∂μ = green P x y) →
    (∀ x, ∑ y, green P x y = 0) ∧ (∀ y, ∑ x, green P x y = 0) ∧
      ∀ᵐ ω ∂μ, (∑ x, φ x ω) / (Fintype.card V : ℝ) = 0 := by
  sorry

end OMA.S_arxiv_1909_01972
