import Mathlib
/-! # Riemannian submanifolds of 2-Wasserstein space
https://mathoverflow.net/questions/438954

Symmetric two-point laws of variable radius on the real line, parametrized by the open Euclidean ray. We use the squared Kantorovich distance so no square roots are needed. -/
namespace OMA.S_mo_438954
open MeasureTheory
open scoped ENNReal
noncomputable def pairLaw {E : Type*} [MeasurableSpace E] (x y : E) : Measure E :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac x + (2:ℝ≥0∞)⁻¹ • Measure.dirac y
noncomputable def law (r : ℝ) := pairLaw r (-r)
noncomputable def wSq (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ γ : {γ : Measure (ℝ × ℝ) // γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
    ∫⁻ p, ENNReal.ofReal ((p.1 - p.2)^2) ∂γ.val

theorem main : (∀ r : ℝ, 0 < r → IsProbabilityMeasure (law r) ∧
    (∫⁻ x, ENNReal.ofReal (x^2) ∂law r) < ⊤) ∧
    ∀ a b : ℝ, 0 < a → 0 < b → wSq (law a) (law b) = ENNReal.ofReal ((a-b)^2) := by sorry
end OMA.S_mo_438954
