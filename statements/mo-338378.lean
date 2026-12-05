import Mathlib

namespace OMA.S_mo_338378

abbrev Edge := ℕ × ℕ

def turn (R : ℕ → List ℕ) (u v : ℕ) : ℕ :=
  (R v)[((R v).idxOf u + 1) % (R v).length]?.getD 0

/-- A connected orientable triangular map with Euler characteristic two.
The list at a vertex gives its neighbors in cyclic order. -/
def sphereTriangulation (m : ℕ) (R : ℕ → List ℕ) : Prop :=
  4 ≤ m ∧
  (∀ u ∈ Finset.range m,
    (R u).Nodup ∧ u ∉ R u ∧ 3 ≤ (R u).length ∧
    ∀ v ∈ R u, v < m ∧ u ∈ R v ∧
      turn R v (turn R u v) = u ∧ turn R (turn R u v) u = v) ∧
  (∃ rank : ℕ → ℕ, ∀ u ∈ Finset.range m, u ≠ 0 →
    ∃ v ∈ R u, rank v < rank u) ∧
  (∑ u ∈ Finset.range m, (R u).length) + 12 = 6 * m

/-- A planar graph can be completed to a triangulation of the sphere. -/
def planar (n : ℕ) (G : ℕ → List ℕ) : Prop :=
  ∃ m ≥ n, ∃ R, sphereTriangulation m R ∧
    ∀ u ∈ Finset.range n, ∀ v ∈ G u, v ∈ R u

def isEdge (n : ℕ) (G : ℕ → List ℕ) (e : Edge) : Prop :=
  e.1 < e.2 ∧ e.2 < n ∧ e.2 ∈ G e.1

theorem main : ∀ (n : ℕ) (G : ℕ → List ℕ), planar n G →
    (∀ u ∈ Finset.range n, (G u).Nodup ∧ 3 ≤ (G u).length ∧
      ∀ v ∈ G u, v < n ∧ u ∈ G v) →
    ∃ C : Finset Edge, (∀ e ∈ C, isEdge n G e) ∧
      (∀ v ∈ Finset.range n, ∃ e ∈ C, e.1 = v ∨ e.2 = v) ∧
      (∑ e ∈ C, ((G e.1).length + (G e.2).length)) ≤ 14 * C.card := by
  sorry

end OMA.S_mo_338378
