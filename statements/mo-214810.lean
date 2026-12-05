import Mathlib

/-! # A Banach-Tarski game
Source: https://mathoverflow.net/questions/214810 -/

namespace OMA.S_mo_214810

open Set MeasureTheory

abbrev E := EuclideanSpace ℝ (Fin 3)

def unitSphere : Set E := Metric.sphere 0 1

def Paradoxical {k : ℕ} (Z : Fin k → Set E) : Prop :=
  (∀ i, Bornology.IsBounded (Z i)) ∧
  ∃ f : Bool → Fin k → (E ≃ᵢ E),
    let U := fun j => ⋃ i, f j i '' Z i
    NullMeasurableSet (U false) volume ∧ NullMeasurableSet (U true) volume ∧
      volume (U false) ≠ volume (U true)

structure Partition where
  piece : Bool → Set E
  disjoint : Disjoint (piece false) (piece true)
  cover : piece false ∪ piece true = unitSphere

/-- The winning condition for Bob on a complete play. -/
def BobWins (X : ℕ → Partition) (b : ℕ → Bool) : Prop :=
  ∀ (k : ℕ) (s : Fin k ↪ ℕ), ¬ Paradoxical (fun i => (X (s i)).piece (b (s i)))

/-- Bob wins: in fact every play is winning for him, so no choice of strategy
or dependence on the previous moves is required. -/
theorem main : ∀ (X : ℕ → Partition) (b : ℕ → Bool), BobWins X b := by
  sorry

end OMA.S_mo_214810
