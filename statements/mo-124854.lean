import Mathlib

/-!
# Area-maximizing unit embedding of a grid graph

Source: https://mathoverflow.net/questions/124854
Credit: @t1c1

The question asks for embeddings of a graph with prescribed edge lengths that maximize the
volume of the convex hull, and claims as an example that for the m x n grid graph with unit
edges in the plane the maximum is attained by the canonical embedding (part of the square
lattice). `main` states that claim for every grid with at least two vertices on each side.
Points of the plane are pairs in `ℝ × ℝ` with Euclidean distance written out, and area is the
Lebesgue measure `MeasureTheory.volume` on `ℝ × ℝ`.
-/

namespace OMA.S_mo_124854

/-- Adjacency in the grid graph on `Fin m × Fin n`: two vertices are adjacent when they share
one coordinate and their other coordinates differ by one. -/
def gridAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- `f` places the grid in the Euclidean plane (points of `ℝ × ℝ`, distance computed by the
Euclidean formula) with every edge of length one. -/
def IsUnitEmbedding {m n : ℕ} (f : Fin m × Fin n → ℝ × ℝ) : Prop :=
  ∀ p q, gridAdj p q → ((f p).1 - (f q).1) ^ 2 + ((f p).2 - (f q).2) ^ 2 = 1

/-- The canonical embedding of the grid as part of the square lattice. -/
def canonical (m n : ℕ) : Fin m × Fin n → ℝ × ℝ :=
  fun p => (((p.1 : ℕ) : ℝ), ((p.2 : ℕ) : ℝ))

theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ f : Fin m × Fin n → ℝ × ℝ, IsUnitEmbedding f →
    MeasureTheory.volume (convexHull ℝ (Set.range f)) ≤
      MeasureTheory.volume (convexHull ℝ (Set.range (canonical m n))) := by
  sorry

end OMA.S_mo_124854

