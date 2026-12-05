import Mathlib

namespace OMA.S_mo_433826

open Set MeasureTheory
open scoped ENNReal

def piece (s : Set ℝ) (a b t : ℝ) : Set ℝ :=
  Ico (a - t) (b - t) ∩ {x | x + t ∈ s}

def Small (s : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b t : ℕ → ℝ,
    (⋃ i, Ico (a i) (b i)) = univ ∧
    Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) ∧
    Pairwise (fun i j => Disjoint (piece s (a i) (b i) (t i)) (piece s (a j) (b j) (t j))) ∧
    (⋃ i, piece s (a i) (b i) (t i)) ⊆ Ico 0 ε

theorem main : ∃ (D : Set (Set ℝ)) (_ : IsSetRing D) (μ : AddContent ℝ≥0∞ D),
    (∀ s : Set ℝ, NullMeasurableSet s volume → s ∈ D ∧ μ s = volume s) ∧
    (∀ s : Set ℝ, Small s ↔ s ∈ D ∧ μ s = 0) := by sorry

end OMA.S_mo_433826
