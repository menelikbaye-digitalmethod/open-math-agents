import Mathlib

/-! Source: https://mathoverflow.net/questions/432513 -/

namespace OMA.S_mo_432513

open MeasureTheory ProbabilityTheory

/-- The joint survival function of the pointwise minimum over M independent
copies of a walk is obtained by raising the single-walk joint survival
function to the Mth power. This uses only the common walk law and applies
in particular to walks with chi-squared increments. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : ℕ) (X : Fin (M + 1) → Ω → ℕ → ℝ),
      iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, Measure.map (X i) μ = Measure.map (X 0) μ) →
      ∀ (times : Finset ℕ) (b : ℕ → ℝ),
        μ {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (M + 1) => X i ω t))} =
          μ {ω | ∀ t ∈ times, b t < X 0 ω t} ^ (M + 1) := by sorry

end OMA.S_mo_432513
