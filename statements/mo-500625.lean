import Mathlib

namespace OMA.S_mo_500625

open MeasureTheory Set
open scoped ENNReal

universe u v

/-- The domain of a relation between two spaces. -/
def domain {X V : Type*} (G : Set (X × V)) : Set X :=
  {x | ∃ y, (x, y) ∈ G}

abbrev H := lp (fun _ : ℕ => ℝ) 2
noncomputable abbrev Y := Lp ℝ ⊤ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))

/-- A closed linear graph with separable target has Borel domain. -/
def PositiveClaim : Prop :=
  ∀ (X : Type u) (V : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace V] [BorelSpace V] [TopologicalSpace.SeparableSpace V],
    ∀ G : Submodule ℝ (X × V), IsClosed (G : Set (X × V)) →
      (∀ y, (0, y) ∈ G → y = 0) → MeasurableSet (domain (G : Set (X × V)))

/-- A densely defined closed operator into `L∞([0, 1])` with non-Borel domain. -/
def Counterexample (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ G : Submodule ℝ (X × Y), IsClosed (G : Set (X × Y)) ∧
    (∀ y, (0, y) ∈ G → y = 0) ∧ Dense (domain (G : Set (X × Y))) ∧
    ¬ MeasurableSet[borel X] (domain (G : Set (X × Y)))

/-- The positive theorem and the counterexamples with sources `ℓ²` and `ℓ² × L∞([0, 1])`. -/
theorem main :
    PositiveClaim.{u, v} ∧
      TopologicalSpace.SeparableSpace H ∧
      ¬ TopologicalSpace.SeparableSpace Y ∧ Counterexample H ∧
      ¬ TopologicalSpace.SeparableSpace (H × Y) ∧ Counterexample (H × Y) := by sorry

end OMA.S_mo_500625
