import Mathlib

/-!
# Reflection paths in orthogonal polygons

See <https://mathoverflow.net/questions/444410>.
We use relative-interior visibility along a horizontal or vertical segment
whose open segment lies inside the polygon.
-/

namespace OMA.S_mo_444410

abbrev Point := ℝ × ℝ

/-- A closed polygonal domain described by its cyclic list of vertices. -/
structure Polygon where
  size : ℕ
  vertex : Fin (size + 4) → Point
  carrier : Set Point

/-- Index of the next vertex in the cyclic boundary. -/
def Polygon.next (P : Polygon) (i : Fin (P.size + 4)) : Fin (P.size + 4) := i + 1

/-- The boundary edge beginning at vertex i. -/
def Polygon.edge (P : Polygon) (i : Fin (P.size + 4)) : Set Point :=
  segment ℝ (P.vertex i) (P.vertex (P.next i))

/-- The edge with its endpoints excluded. -/
def Polygon.openEdge (P : Polygon) (i : Fin (P.size + 4)) : Set Point :=
  openSegment ℝ (P.vertex i) (P.vertex (P.next i))

/-- The edge beginning at vertex i is vertical. -/
def Polygon.vertical (P : Polygon) (i : Fin (P.size + 4)) : Prop :=
  (P.vertex i).1 = (P.vertex (P.next i)).1

/-- The boundary is a simple orthogonal polygon inside the unit square. -/
def Polygon.Valid (P : Polygon) : Prop :=
  P.carrier ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
  P.carrier = closure (interior P.carrier) ∧
  IsConnected (interior P.carrier) ∧
  frontier P.carrier = ⋃ i, P.edge i ∧
  Function.Injective P.vertex ∧
  (∀ i, P.vertical i ∨ (P.vertex i).2 = (P.vertex (P.next i)).2) ∧
  (∀ i, P.vertical (P.next i) ↔ ¬ P.vertical i) ∧
  ∀ i j, i ≠ j → ∀ x ∈ P.edge i ∩ P.edge j,
    (P.next i = j ∧ x = P.vertex j) ∨ (P.next j = i ∧ x = P.vertex i)

/-- The distances between distinct parallel edges visible to each other. -/
def Polygon.visibleDistances (P : Polygon) : Set ℝ :=
  {d | ∃ (i j : Fin (P.size + 4)) (u v : Point),
    i ≠ j ∧ u ∈ P.openEdge i ∧ v ∈ P.openEdge j ∧
    openSegment ℝ u v ⊆ interior P.carrier ∧
    ((P.vertical i ∧ P.vertical j ∧ u.2 = v.2 ∧ d = |u.1 - v.1|) ∨
      (¬ P.vertical i ∧ ¬ P.vertical j ∧ u.1 = v.1 ∧ d = |u.2 - v.2|))}

/-- Reflect the velocity across the line parallel to the edge. -/
noncomputable def Polygon.reflect (P : Polygon) (i : Fin (P.size + 4))
    (v : Point) : Point := by
  classical
  exact if P.vertical i then (-v.1, v.2) else (v.1, -v.2)

/-- A reflection path with exactly k bounces. A vertex of the polygon may occur at a
path endpoint. Each bounce occurs in the relative interior of an edge. -/
def Polygon.HasPath (P : Polygon) (x y : Point) (k : ℕ) : Prop :=
  x ∈ P.carrier ∧ y ∈ P.carrier ∧
  ∃ p : ℕ → Point,
    p 0 = x ∧ p (k + 1) = y ∧
    (∀ a ≤ k, p a ≠ p (a + 1) ∧ openSegment ℝ (p a) (p (a + 1)) ⊆ interior P.carrier) ∧
    ∀ a < k, ∃ (i : Fin (P.size + 4)) (t : ℝ),
      p (a + 1) ∈ P.openEdge i ∧ 0 < t ∧
      p (a + 2) - p (a + 1) = t • P.reflect i (p (a + 1) - p a)

/-- The proposed bound for the minimum number of reflections on reachable pairs. -/
theorem main :
    ∃ bound : ℝ → ℕ, ∀ (P : Polygon) (δ : ℝ) (x y : Point),
      P.Valid → IsLeast P.visibleDistances δ →
      (∃ k, P.HasPath x y k) → ∃ k ≤ bound δ, P.HasPath x y k := by
  sorry

end OMA.S_mo_444410
