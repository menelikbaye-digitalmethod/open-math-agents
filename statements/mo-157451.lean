import Mathlib

/-!
# Decay for the heat equation with quadratic inward boundary flux

Source: https://mathoverflow.net/questions/157451
Credit: @jaredwilder

READING CHOICES:
- We answer the explicit exponential-decay alternative, for nontrivial nonnegative initial data. The identically zero solution is excluded.
- We use the renormalized weak formulation of the heat equation, valid for regular classical solutions by the chain rule and Green identity. The volume measure is mu, the surface measure is sigma, and q is the squared spatial gradient. The abstract formulation permits any bounded domain having finite volume and boundary surface measure, without fixing the dimension or interval.
- The identity for all twice differentiable scalar tests F is the integrated heat equation: the time derivative of the integral of F(u) equals minus one half of the interior F''(u) times the squared gradient plus the boundary F'(u) times u squared. The inward-normal convention fixes the sign of the boundary term.
- Regularity is expressed by continuity of these integrated tests at the initial time and their differentiability at positive times. Initial data are nontrivial if bounded below by a positive number on a measurable set of positive volume.
- No existence theorem or sharp polynomial rate is asserted; the result rules out every strictly positive exponential rate for such solutions.
-/

open MeasureTheory Set

namespace OMA.S_mo_157451

universe u

def HeatFlow {X : Type u} [MeasurableSpace X] (μ σ : Measure X)
    (u q : ℝ → X → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x, 0 ≤ u t x) ∧
  (∀ t ≥ 0, ∀ x, 0 ≤ q t x) ∧
  (∀ t ≥ 0, Measurable (u t)) ∧
  (∀ (F G H : ℝ → ℝ),
    (∀ r ≥ 0, HasDerivAt F (G r) r ∧ HasDerivAt G (H r) r) →
    ContinuousOn (fun t => ∫ x, F (u t x) ∂μ) (Ici 0) ∧
    ∀ t > 0, HasDerivAt (fun s => ∫ x, F (u s x) ∂μ)
      (-(1/2:ℝ) * ((∫ x, H (u t x) * q t x ∂μ) +
        ∫ x, G (u t x) * (u t x)^2 ∂σ)) t)

/-- A nontrivial nonnegative heat flow with quadratic inward flux cannot decay uniformly at a positive exponential rate. -/
theorem main : ∀ (X : Type u) [MeasurableSpace X] (μ σ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] (u q : ℝ → X → ℝ),
    HeatFlow μ σ u q →
    (∃ a > 0, ∃ S : Set X, MeasurableSet S ∧ 0 < μ.real S ∧
      ∀ x ∈ S, a ≤ u 0 x) →
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ 0, ∀ x, u t x ≤ C * Real.exp (-c*t) := by
  sorry

end OMA.S_mo_157451
