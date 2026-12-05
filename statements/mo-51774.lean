import Mathlib

/-! # Are there properties of polynomials reflected in the asymptotic distribution of their zeros?
https://mathoverflow.net/questions/51774

One reverse implication: a conjugation-asymmetric limiting zero distribution
forces non-real coefficients eventually. Asymmetry is detected by integration
of a bounded continuous test function and its reflection.
-/
namespace OMA.S_mo_51774
open Polynomial Filter MeasureTheory
open scoped Topology

noncomputable def zeroAverage (p : ℂ[X]) (f : ℂ → ℝ) : ℝ :=
  (p.roots.map f).sum / p.natDegree

theorem main : ∀ (p : ℕ → ℂ[X]) (μ : Measure ℂ) [IsProbabilityMeasure μ],
    (∀ n, 0 < (p n).natDegree) →
    (∀ f : ℂ → ℝ, Continuous f → (∃ C : ℝ, ∀ z, |f z| ≤ C) →
      Tendsto (fun n => zeroAverage (p n) f) atTop (𝓝 (∫ z, f z ∂μ))) →
    (∃ f : ℂ → ℝ, Continuous f ∧ (∃ C : ℝ, ∀ z, |f z| ≤ C) ∧
      (∫ z, f z ∂μ) ≠ ∫ z, f (starRingEnd ℂ z) ∂μ) →
    ∀ᶠ n in atTop, ∃ k, ((p n).coeff k).im ≠ 0 := by sorry
end OMA.S_mo_51774
