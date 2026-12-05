import Mathlib

/-!
# Must a graph isomorphism intertwine central symmetries of polytopes?

Source: https://mathoverflow.net/questions/439787

This is version (1) in David E Speyer's clarification. A polytope is given
by its vertices; each must be a unique maximizer of some linear functional.
The polytope is their convex hull. An edge is exposed by a linear functional
which is maximal at exactly its two endpoints. We center each polytope at zero.
-/
namespace OMA.S_mo_439787

abbrev Point (d : ℕ) := Fin d → ℝ

def dot {d : ℕ} (c x : Point d) : ℝ := ∑ k, c k * x k

structure Polytope (n d : ℕ) where
  vertex : Fin n → Point d
  opposite : Equiv.Perm (Fin n)
  central : ∀ i, vertex (opposite i) = -vertex i
  extreme : ∀ i, ∃ c : Point d, ∀ j, j ≠ i → dot c (vertex j) < dot c (vertex i)

def edge {n d : ℕ} (V : Fin n → Point d) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ c : Point d, dot c (V i) = dot c (V j) ∧
    ∀ k, k ≠ i → k ≠ j → dot c (V k) < dot c (V i)

theorem main : ∀ (n d e : ℕ) (P : Polytope n d) (Q : Polytope n e)
    (σ : Equiv.Perm (Fin n)),
    (∀ i j, edge P.vertex i j ↔ edge Q.vertex (σ i) (σ j)) →
    ∀ i, σ (P.opposite i) = Q.opposite (σ i) := by
  sorry

end OMA.S_mo_439787
