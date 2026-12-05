import Mathlib

/-! Invertibility of an inverse problem
https://mathoverflow.net/questions/188333 -/

namespace OMA.S_mo_188333
open MeasureTheory

/-- A sufficient localization condition for uniqueness, and a counterexample
without such hypotheses. Here `μ t` can be the normalized surface measure of
`V_t`: every ball must contain some member up to a null set. Known positive
normalization does not change uniqueness. The second assertion uses the
ordinary arclength parametrization `s ↦ (t,s)` of all parallel vertical lines. -/
theorem main :
    (∀ (n : ℕ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))),
      (∀ t, IsProbabilityMeasure (μ t)) →
      (∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∃ t, ∀ᵐ y ∂μ t, dist y x < r) →
      ∀ p q : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous p → HasCompactSupport p → Continuous q → HasCompactSupport q →
        (∀ t, (∫ y, p y ∂μ t) = ∫ y, q y ∂μ t) → p = q) ∧
    (∃ p : ℝ × ℝ → ℝ, Continuous p ∧ HasCompactSupport p ∧ p ≠ 0 ∧
      ∀ t : ℝ, Integrable (fun s : ℝ => p (t,s)) ∧
        (∫ s : ℝ, p (t,s)) = 0) := by sorry

end OMA.S_mo_188333
