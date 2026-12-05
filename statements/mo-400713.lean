import Mathlib

/-!
# Selecting three vertices in a convex polygon

Source: https://mathoverflow.net/questions/400713

At a trial distance, connect distinct vertices whose distance meets the
threshold. A positive trace of the cube of the adjacency matrix detects a
feasible triangle. Binary search over pairwise distances with fast matrix
multiplication gives a subcubic algorithm. The criterion works for any
finite list of points, in particular the vertices of a convex polygon.
-/

namespace OMA.S_mo_400713

universe u

noncomputable def adjacency {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℕ := by
  classical
  exact fun i j => if i ≠ j ∧ t ≤ dist (p i) (p j) then 1 else 0

def candidate {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α)
    (i j k : Fin n) : ℝ := min (dist (p i) (p j))
      (min (dist (p j) (p k)) (dist (p k) (p i)))

theorem main : ∀ (α : Type u) [MetricSpace α] (n : ℕ) (p : Fin n → α),
    (∀ t : ℝ, let A := adjacency p t
      0 < (A * A * A).trace ↔
        ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k) ∧
    (3 ≤ n → ∃ (i j : Fin n), i ≠ j ∧
      (∀ t : ℝ, let A := adjacency p t
        0 < (A * A * A).trace ↔ t ≤ dist (p i) (p j))) := by
  sorry

end OMA.S_mo_400713
