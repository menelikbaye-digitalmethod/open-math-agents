import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace OMA.S_mo_486856

local instance : MeasurableSpace C(unitInterval, ℝ) := borel _

/-- Paths start at zero and carry the metric inherited from the uniform norm. -/
abbrev Paths := {w : C(unitInterval, ℝ) // w 0 = 0}

/-- The Wiener law on the unit interval, specified using the finite-dimensional
distributions of Mathlib's real Brownian motion. -/
def IsWienerLaw (μ : Measure Paths) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ 1),
      HasLaw
        (fun (w : Paths) (t : I) =>
          w.val ⟨(t.val : ℝ), t.val.property, by exact_mod_cast hI t.val t.property⟩)
        (BrownianReal.projectiveFamily I) μ

/-- MathOverflow 486856. Does every integrable function have almost every
point as a Lebesgue point for Wiener measure and the uniform metric? -/
theorem main :
    ∀ (μ : Measure Paths), IsWienerLaw μ →
      ∀ (f : Paths → ℝ), Integrable f μ →
        ∀ᵐ x ∂μ,
          Tendsto
            (fun r : ℝ =>
              (∫ y in Metric.ball x r, |f y - f x| ∂μ) / μ.real (Metric.ball x r))
            (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  sorry

end OMA.S_mo_486856
