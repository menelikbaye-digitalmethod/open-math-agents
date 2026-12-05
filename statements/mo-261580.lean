import Mathlib

/-! Source: https://mathoverflow.net/questions/261580 -/

namespace OMA.S_mo_261580

open MeasureTheory ProbabilityTheory

noncomputable def hypoexp : List ℝ → Measure ℝ
  | [] => Measure.dirac 0
  | [r] => expMeasure r
  | r :: s :: rs =>
      ((expMeasure r).prod (hypoexp (s :: rs))).map (fun z : ℝ × ℝ => z.1 + z.2)

/-- Are the marginals and the ordering sufficient to determine the law of the difference? -/
theorem main : ∀ (a b : List ℝ), 0 < b.length → b.length < a.length →
    (∀ r ∈ a, 0 < r) → (∀ r ∈ b, 0 < r) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y X' Y' : Ω → ℝ),
    Measurable X → Measurable Y → Measurable X' → Measurable Y' →
    μ.map X = hypoexp a → μ.map Y = hypoexp b →
    μ.map X' = hypoexp a → μ.map Y' = hypoexp b →
    (∀ ω, Y ω < X ω) → (∀ ω, Y' ω < X' ω) →
    μ.map (fun ω => X ω - Y ω) = μ.map (fun ω => X' ω - Y' ω) := by sorry

end OMA.S_mo_261580
