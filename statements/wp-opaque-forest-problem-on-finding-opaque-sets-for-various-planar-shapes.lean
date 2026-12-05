import Mathlib

open scoped ENNReal

namespace OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Arc := Set.Icc (0 : ℝ) 1 → Plane

def square : Set Plane :=
  {p | ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1}

def Opaque (barrier : Set Plane) : Prop :=
  ∀ (base direction : Plane), direction ≠ 0 →
    (∃ t : ℝ, base + t • direction ∈ square) →
      ∃ t : ℝ, base + t • direction ∈ barrier

noncomputable def totalLength (curves : ℕ → Arc) : ℝ≥0∞ :=
  ∑' i, eVariationOn (curves i) Set.univ

/-- The predicted minimum total length for an opaque barrier of the unit square. -/
theorem main :
    ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
      totalLength curves < ⊤ →
      Opaque (⋃ i, Set.range (curves i)) →
        ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength curves := by
  sorry

end OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
