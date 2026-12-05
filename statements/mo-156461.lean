import Mathlib
/-! # Can truncated/non-smooth distributions be used as priors/posteriors in Variational Bayesian methods?
Source: https://mathoverflow.net/questions/156461 -/
open MeasureTheory Set
namespace OMA.S_mo_156461
/-- The mean-field coordinate objective, with other coordinates held at law `ν`,
is maximized by the normalized exponential of the expected log joint on the
allowed region `s`. No smoothness of the boundary or density is required.
This applies to truncated Gaussian scores as well as other hard limits.
The theorem concerns a coordinate update on fixed hard support; it does not
assert computational tractability or convergence for arbitrary models. -/
theorem main :
    ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
      (s : Set X) (hs : MeasurableSet s) (L : X → Y → ℝ),
      (∀ x ∈ s, Integrable (L x) ν) →
      let g : X → ℝ := fun x => ∫ y, L x y ∂ν
      let Z : ℝ := ∫ x in s, Real.exp (g x) ∂μ
      IntegrableOn (fun x => Real.exp (g x)) s μ → 0 < Z →
      let p : X → ℝ := s.indicator (fun x => Real.exp (g x) / Z)
      (∀ x, 0 ≤ p x) ∧ (∀ x ∉ s, p x = 0) ∧ Integrable p μ ∧
      (∫ x, p x ∂μ) = 1 ∧
      Integrable (fun x => p x * (g x - Real.log (p x))) μ ∧
      (∫ x, p x * (g x - Real.log (p x)) ∂μ) = Real.log Z ∧
      ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → (∀ x ∉ s, q x = 0) →
        Integrable q μ → (∫ x, q x ∂μ) = 1 →
        Integrable (fun x => q x * (g x - Real.log (q x))) μ →
        (∫ x, q x * (g x - Real.log (q x)) ∂μ) ≤
          ∫ x, p x * (g x - Real.log (p x)) ∂μ := by sorry
end OMA.S_mo_156461
