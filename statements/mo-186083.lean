import Mathlib

/-! Source: https://mathoverflow.net/questions/186083 -/

open MeasureTheory Set

namespace OMA.S_mo_186083

noncomputable def mollify (φ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, φ y * f (x - y)

/-- Every nonnegative, normalized smooth kernel supported on the unit interval
admits a continuous nonnegative input with a unique maximum at zero for which
the mollified function has two distinct global maximizers. -/
theorem main : ∀ (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ → (∀ y, 0 ≤ φ y) →
    (∀ y, y ∉ Icc (-1 : ℝ) 1 → φ y = 0) →
    (∫ y in (-1 : ℝ)..1, φ y) = 1 →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ≠ 0, f x < f 0) ∧
      ∃ u v : ℝ, u ≠ v ∧ (∀ x, mollify φ f x ≤ mollify φ f u) ∧
        (∀ x, mollify φ f x ≤ mollify φ f v) := by sorry

end OMA.S_mo_186083
