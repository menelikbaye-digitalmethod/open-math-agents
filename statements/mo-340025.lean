import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_340025

/-- A real-valued jointly measurable Radon–Nikodym density for two kernels. -/
def JointDensity {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    (ν μ : Kernel A X) : Prop :=
  ∃ f : A × X → ℝ, Measurable f ∧ (∀ p, 0 ≤ f p) ∧
    ∀ a s, MeasurableSet s →
      (∫⁻ x in s, ENNReal.ofReal (f (a, x)) ∂μ a) = ν a s

/-- A countably generated target admits jointly measurable versions for any
parameter space. With arbitrary target σ-algebras such a version can fail. -/
theorem main :
    (∀ (A X : Type) [MeasurableSpace A] [MeasurableSpace X]
      [MeasurableSpace.CountablyGenerated X] (ν μ : Kernel A X)
      [IsMarkovKernel ν] [IsMarkovKernel μ],
      (∀ a, ν a ≪ μ a) → JointDensity ν μ) ∧
    ∃ (A X : Type) (mA : MeasurableSpace A) (mX : MeasurableSpace X),
      letI := mA
      letI := mX
      ∃ ν μ : Kernel A X, IsMarkovKernel ν ∧ IsMarkovKernel μ ∧
        (∀ a, ν a ≪ μ a) ∧ ¬ JointDensity ν μ := by
  sorry

end OMA.S_mo_340025
