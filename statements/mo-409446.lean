import Mathlib

/-! # A tricky integral equation
https://mathoverflow.net/questions/409446

A centered integral remainder gives an exact representation and a two-sided bound for any probability law (in particular one with density p). Continuous differentiability suffices for the smoothness hypothesis.
-/
namespace OMA.S_mo_409446
open MeasureTheory

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ),
    ContDiff ℝ 1 f → Integrable (fun x : ℝ => x) μ → Integrable f μ →
    let m := ∫ x : ℝ, x ∂μ
    let R := fun x : ℝ => ∫ t in m..x, deriv f t - deriv f m
    let ε := (∫ x, f x ∂μ) - f m
    Integrable R μ ∧ ε = ∫ x, R x ∂μ ∧ |ε| ≤ ∫ x, |R x| ∂μ := by sorry

end OMA.S_mo_409446
