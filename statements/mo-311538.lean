import Mathlib

/-!
# About the compactness of minimal surfaces

Source: https://mathoverflow.net/questions/311538
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace OMA.S_mo_311538

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def divergence {n : ℕ} (φ : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y : Space n => φ y i) x (EuclideanSpace.single i 1)

/-- The usual divergence-test definition of the relative perimeter on an open set. -/
noncomputable def openPerimeter {n : ℕ} (E V : Set (Space n)) : ℝ≥0∞ :=
  ⨆ (φ : Space n → Space n)
    (_ : ContDiff ℝ 1 φ ∧ IsCompact (tsupport φ) ∧ tsupport φ ⊆ V ∧
      ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x in V, E.indicator (divergence φ) x)

/-- A Caccioppoli set in `U`, with its perimeter measure `μ`.
The identification on open subsets is the variation characterization of the
perimeter measure. Compact subsets of `U` have finite perimeter measure. -/
def HasPerimeterMeasure {n : ℕ} (E U : Set (Space n)) (μ : Measure (Space n)) : Prop :=
  MeasurableSet E ∧
  (∀ K : Set (Space n), IsCompact K → K ⊆ U → μ K < ∞) ∧
  (∀ V : Set (Space n), IsOpen V → V ⊆ U → μ V = openPerimeter E V)

/-- If a Caccioppoli set minimizes perimeter on every compact subset of an open
set (among Caccioppoli competitors differing only inside that compact set),
then it minimizes perimeter in the open set against all compact perturbations. -/
theorem main : ∀ {n : ℕ} (U A : Set (Space n)) (μ : Measure (Space n)),
    IsOpen U → HasPerimeterMeasure A U μ →
    (∀ (K B : Set (Space n)) (ν : Measure (Space n)),
      IsCompact K → K ⊆ U → HasPerimeterMeasure B U ν →
      (A \ B) ∪ (B \ A) ⊆ K → μ K ≤ ν K) →
    ∀ (B : Set (Space n)) (ν : Measure (Space n)),
      HasPerimeterMeasure B U ν →
      (∃ K : Set (Space n), IsCompact K ∧ K ⊆ U ∧ (A \ B) ∪ (B \ A) ⊆ K) →
      μ U ≤ ν U := by
  sorry

end OMA.S_mo_311538
