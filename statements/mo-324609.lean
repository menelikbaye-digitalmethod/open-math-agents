import Mathlib
/-! # Off-diagonal estimates for Poisson kernels on manifolds
Source: https://mathoverflow.net/questions/324609

A conditional Gaussian-to-Poisson estimate on any metric space. The parameter
`a` is `(dimension + 1)/2`. Subordination is written in inverse heat time.
The integrability assumptions explicitly ensure that the ordinary real Bochner
integrals used here exist.
-/
namespace OMA.S_mo_324609
open MeasureTheory Set
theorem main :
 ∀ (X : Type) [MetricSpace X] (h p : ℝ → X → X → ℝ)
 (a C c : ℝ), 0 < a → 0 ≤ C → 0 < c →
 (∀ (u : ℝ) (x y : X), 0 < u →
 h (1/u) x y ≤ C * u ^ (a - 1/2) * Real.exp (-(dist x y ^ 2 / c * u))) →
 (∀ (s : ℝ) (x y : X), 0 < s →
 p s x y = s / (2 * Real.sqrt Real.pi) *
 ∫ u in Ioi (0 : ℝ), u ^ (- (1/2 : ℝ)) * Real.exp (-(s^2/4*u)) * h (1/u) x y) →
 (∀ (s : ℝ) (x y : X), 0 < s → IntegrableOn
 (fun u : ℝ => u ^ (-(1/2 : ℝ)) * Real.exp (-(s^2/4*u)) * h (1/u) x y) (Ioi 0)) →
 (∀ (r : ℝ), 0 < r → IntegrableOn
 (fun u : ℝ => u ^ (a-1) * Real.exp (-(r*u))) (Ioi 0)) →
 ∀ (s : ℝ) (x y : X), 0 < s →
 p s x y ≤ s / (2 * Real.sqrt Real.pi) * C *
 (1 / (s^2/4 + dist x y ^ 2/c)) ^ a * Real.Gamma a := by sorry
end OMA.S_mo_324609
