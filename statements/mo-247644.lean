import Mathlib

namespace OMA.S_mo_247644

open MeasureTheory ProbabilityTheory

/-- MathOverflow 247644, Bound on the joint distribution of three real random variables with given
two dimensional marginals (https://mathoverflow.net/questions/247644).

Let X, Y, Z be real random variables whose pairwise distributions (X, Y), (Y, Z), and (Z, X)
are each standard bivariate normal N(0, I_2). Then:
1. X * Y * Z is integrable and E[X * Y * Z] ≤ √(2 / π);
2. There exist such X, Y, Z achieving E[X * Y * Z] = (√(2 / π))^3. -/
theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y Z : Ω → ℝ), Measurable X → Measurable Y → Measurable Z →
      Measure.map (fun ω => (X ω, Y ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1) →
      Measure.map (fun ω => (Y ω, Z ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1) →
      Measure.map (fun ω => (Z ω, X ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1) →
      Integrable (fun ω => X ω * Y ω * Z ω) P ∧
        ∫ ω, X ω * Y ω * Z ω ∂P ≤ Real.sqrt (2 / Real.pi)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ), Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      Measure.map (fun ω => (X ω, Y ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      Measure.map (fun ω => (Y ω, Z ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      Measure.map (fun ω => (Z ω, X ω)) P = (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      ∫ ω, X ω * Y ω * Z ω ∂P = (Real.sqrt (2 / Real.pi)) ^ 3) := by
  sorry

end OMA.S_mo_247644
