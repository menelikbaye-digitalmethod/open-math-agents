import Mathlib
/-! # Geometric construction of uniform measure on plane partitions in a box
Source: https://mathoverflow.net/questions/90314

The height array model of boxed plane partitions is used. Independent real
coordinates are cut into c+1 equal half-open bins. Retaining the monotone
arrays gives a finite union of equal-volume, disjoint boxes. The last clause
states equality of the conditional probabilities of every two arrays.
-/
namespace OMA.S_mo_90314
open Set MeasureTheory
abbrev Grid (a b : ℕ) := Fin a × Fin b
def MonotoneHeights {a b c : ℕ} (h : Grid a b → Fin (c+1)) : Prop :=
  ∀ i j : Grid a b, i.1 ≤ j.1 → i.2 ≤ j.2 → h j ≤ h i
abbrev PP (a b c : ℕ) := {h : Grid a b → Fin (c+1) // MonotoneHeights h}
def cell {a b c : ℕ} (h : PP a b c) : Set (Grid a b → ℝ) :=
  Set.univ.pi (fun i => Set.Ico ((h.val i).val / (c+1 : ℝ)) (((h.val i).val + 1) / (c+1 : ℝ)))
def region (a b c : ℕ) : Set (Grid a b → ℝ) := ⋃ h : PP a b c, cell h
theorem main : ∀ a b c : ℕ,
  (∀ h : PP a b c, MeasurableSet (cell h) ∧
    cell h ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) ∧
    volume (cell h) = ENNReal.ofReal ((1 / (c+1 : ℝ)) ^ (a*b))) ∧
  (∀ h k : PP a b c, h ≠ k → Disjoint (cell h) (cell k)) ∧
  0 < volume (region a b c) ∧ volume (region a b c) < ⊤ ∧
  (∀ h k : PP a b c,
    volume (cell h) / volume (region a b c) =
    volume (cell k) / volume (region a b c)) := by sorry
end OMA.S_mo_90314
