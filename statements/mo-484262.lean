import Mathlib

/-! # Stability of stochastic differential equations
Source: https://mathoverflow.net/questions/484262 -/

open MeasureTheory Filter
open scoped Topology
namespace OMA.S_mo_484262

/-- The proposed implication from well-posedness alone to weak stability,
restricted to scalar time-homogeneous equations with zero diffusion. The
laws at time `t` are the pushforwards by the measurable solution map. -/
theorem main :
    ∀ (a : ℝ → ℝ) (_ : Measurable a) (_ : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
      (Φ : ℝ → ℝ → ℝ),
      (∀ x, ∃! u : ℝ → ℝ,
        Continuous u ∧ (∀ t < 0, u t = x) ∧
        ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) →
      (∀ x, Continuous (Φ x) ∧ (∀ t < 0, Φ x t = x) ∧
        ∀ t ≥ 0, Φ x t = x + ∫ s in (0 : ℝ)..t, a (Φ x s)) →
      (∀ t, Measurable (fun x => Φ x t)) →
      ∀ (μn : ℕ → Measure ℝ) (μ : Measure ℝ),
        (∀ n, IsProbabilityMeasure (μn n)) → IsProbabilityMeasure μ →
        (∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ))) →
        ∀ t ≥ 0, ∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun n => ∫ x, f x ∂Measure.map (fun y => Φ y t) (μn n)) atTop
            (𝓝 (∫ x, f x ∂Measure.map (fun y => Φ y t) μ)) := by sorry
end OMA.S_mo_484262
