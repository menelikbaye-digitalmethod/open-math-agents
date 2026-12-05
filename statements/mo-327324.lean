import Mathlib

/-!
# Cups in a bounded strictly convex domain

Source: https://mathoverflow.net/questions/327324
Credit: @saphitv

The author confirms boundedness in the comments. Surface measure is
(n−1)-dimensional Hausdorff measure. Strict convexity is imposed on the
closure so that a nontrivial boundary segment is excluded. The final clause
asks for a counterexample to the extension to arbitrary convex domains.
-/

namespace OMA.S_mo_327324

open Set Metric MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A nonempty connected component left after an affine hyperplane is removed. -/
def IsCup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D C : Set E) : Prop :=
  ∃ (l : E →L[ℝ] ℝ) (t : ℝ) (x : E), l ≠ 0 ∧ x ∈ closure D ∧ l x ≠ t ∧
    C = connectedComponentIn (closure D ∩ {y | l y ≠ t}) x

/-- Disjoint cups avoid the protected compact set and cover all but an arbitrarily
small amount of the boundary surface measure. -/
def CanPeel {n : ℕ} (D : Set (Space n)) : Prop :=
  ∀ (K : Set (Space n)), IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (C : Fin m → Set (Space n)),
      (∀ i, IsCup D (C i) ∧ Disjoint (C i) K) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Measure.hausdorffMeasure ((n : ℝ) - 1) (frontier D \ ⋃ i, C i) < ENNReal.ofReal ε

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ D : Set (Space n), D.Nonempty → IsOpen D →
      Bornology.IsBounded D → Convex ℝ D → StrictConvex ℝ (closure D) → CanPeel D) ∧
    (∃ (n : ℕ) (D : Set (Space n)), 0 < n ∧ D.Nonempty ∧ IsOpen D ∧
      Bornology.IsBounded D ∧ Convex ℝ D ∧ ¬ CanPeel D) := by
  sorry

end OMA.S_mo_327324
