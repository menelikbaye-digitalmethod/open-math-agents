import Mathlib

/-!
# A proposed characterization of Cauchy filters

Source: https://mathoverflow.net/questions/284101 (Taras Banakh).
Credit: @matteson

This is Conjecture M. The power set of X is represented by characteristic
functions X -> Bool with its product topology, independently of the metric
topology on X. Analyticity is Mathlib's descriptive-set-theoretic AnalyticSet.
Filters are proper. Positive distance is expressed by a uniform positive
lower bound on all cross-distances, equivalently positive infimum distance
because both filter-positive sets are nonempty.
-/

namespace OMA.S_mo_284101

/-- The subset represented by a Boolean characteristic function. -/
def representedSet {X : Type} (s : X → Bool) : Set X := {x | s x = true}

/-- Analyticity in the natural product topology on the power set. -/
def IsAnalyticFilter {X : Type} (F : Filter X) : Prop :=
  MeasureTheory.AnalyticSet {s : X → Bool | representedSet s ∈ F}

/-- The source's F-positive sets: sets meeting every filter member. -/
def IsPositive {X : Type} (F : Filter X) (A : Set X) : Prop :=
  ∀ U ∈ F, (A ∩ U).Nonempty

/-- The proposed equivalence for arbitrary countable metric spaces. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [Countable X] (F : Filter X),
      Filter.NeBot F → IsAnalyticFilter F →
        (¬ Cauchy F ↔
          ∃ A B : Set X, IsPositive F A ∧ IsPositive F B ∧
            ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, ∀ b ∈ B, ε ≤ dist a b) := by
  sorry

end OMA.S_mo_284101
