import Mathlib

namespace OMA.S_arxiv_2403_19237

open MeasureTheory

abbrev Rule := ℝ × ℝ × ℝ → ℝ

/-- The probability of predicting the first label, with a fair coin at equal distances. -/
noncomputable def nearest : Rule := fun (x,y,z) =>
  if |x-y| < |z-y| then 1 else if |z-y| < |x-y| then 0 else 1/2

/-- Expectation of a nonnegative payoff. -/
noncomputable def expected (P : Measure ℝ) (f : ℝ → ℝ) :=
  (∫⁻ x, ENNReal.ofReal (f x) ∂P).toReal

/-- Independent reference samples X and Z and an independent target from either class with equal prior. -/
noncomputable def accuracy (P Q : Measure ℝ) (ψ : Rule) : ℝ :=
  (expected P (fun x => expected P (fun y => expected Q (fun z => ψ (x,y,z)))) +
   expected P (fun x => expected Q (fun y => expected Q (fun z => 1 - ψ (x,y,z))))) / 2

theorem main : ∀ (P Q : Measure ℝ), IsProbabilityMeasure P → IsProbabilityMeasure Q →
    P ≠ Q → 1/2 < accuracy P Q nearest ∧
      ∀ ψ : Rule, Measurable ψ → (∀ t, ψ t ∈ Set.Icc 0 1) → accuracy P Q ψ ≤ accuracy P Q nearest := by sorry

end OMA.S_arxiv_2403_19237
