import Mathlib

/-!
# About a property of bounded closed convex set

Source: https://mathoverflow.net/questions/265618
Credit: @fengerzh

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_265618

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonempty bounded closed convex sets are the competitors. -/
def admissible (A : Set E) : Prop :=
  A.Nonempty ∧ Bornology.IsBounded A ∧ IsClosed A ∧ Convex ℝ A

/-- The level hyperplanes of a unit functional support A on opposite sides
and touch it at x and y. Their distance is the difference in levels. -/
def supportingGap (A : Set E) (φ : E →L[ℝ] ℝ) (d : ℝ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, (∀ z ∈ A, φ x ≤ φ z ∧ φ z ≤ φ y) ∧ d = φ y - φ x

/-- Extended nonnegative values give the empty family of supporting pairs
infimum infinity, without assigning a spurious width of zero. -/
noncomputable def minimumWidth (A : Set E) : ENNReal :=
  sInf {w | ∃ (φ : E →L[ℝ] ℝ) (d : ℝ),
    ‖φ‖ = 1 ∧ supportingGap A φ d ∧ w = ENNReal.ofReal d}

/-- Literal supporting-hyperplane reading of the question in a real Banach
space. The conclusion requires attainment in every unit dual direction. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (A : Set X), admissible A →
      (∀ B : Set X, admissible B → B ⊂ A → minimumWidth B < minimumWidth A) →
      (∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A) →
      ∃ d : ℝ, ∀ φ : X →L[ℝ] ℝ, ‖φ‖ = 1 → supportingGap A φ d := by
  sorry

end OMA.S_mo_265618
