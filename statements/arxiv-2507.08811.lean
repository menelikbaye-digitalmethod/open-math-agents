import Mathlib

/-!
Abrams, Ganzell, Landau, Landau, Pommersheim, and Zaslow,
Optimal estimators for threshold-based quality measures, Conjecture 1.
Equation (2) uses a strict tolerance. Applying a translation to the
independent base samples gives the samples from the translated law.

Source: https://arxiv.org/abs/2507.08811
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2507_08811

open MeasureTheory
open scoped ENNReal

noncomputable def quality {n : ℕ} (μ : Measure ℝ) (δ : ℝ)
    (e : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ θ : ℝ, Measure.pi (fun _ : Fin n => μ)
    {x | |e (fun i => x i + θ) - θ| < δ}

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
    ∀ δ : ℝ, 0 < δ → ∃ e : (Fin n → ℝ) → ℝ, Measurable e ∧
      (∀ x θ, e (fun i => x i + θ) = e x + θ) ∧
      ∀ f : (Fin n → ℝ) → ℝ, Measurable f → quality μ δ f ≤ quality μ δ e := by sorry

end OMA.S_arxiv_2507_08811
