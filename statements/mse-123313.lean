import Mathlib

/-!
# A square whose vertices appear out of cyclic order

Source: https://math.stackexchange.com/questions/123313
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The displayed rectilinear polygon is simple and passes the four
corners of a square in the order (0,0), (2,2), (2,0), (0,2).
We check that successive edges meet perpendicularly and that
nonadjacent edges have disjoint bounding rectangles.
-/

namespace OMA.S_mse_123313

abbrev Vertex := ℤ × ℤ

def vertex : Fin 10 → Vertex :=
  ![(0,0),(-1,0),(-1,-2),(4,-2),(4,2),(2,2),(2,0),(1,0),(1,2),(0,2)]

def horizontal (i : Fin 10) : Prop :=
  (vertex i).2 = (vertex (i+1)).2 ∧ (vertex i).1 ≠ (vertex (i+1)).1

def vertical (i : Fin 10) : Prop :=
  (vertex i).1 = (vertex (i+1)).1 ∧ (vertex i).2 ≠ (vertex (i+1)).2

def separated (i j : Fin 10) : Prop :=
  let a := vertex i
  let b := vertex (i+1)
  let c := vertex j
  let d := vertex (j+1)
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2 b.2 < min c.2 d.2 ∨ max c.2 d.2 < min a.2 b.2

theorem main :
    (∀ i, (horizontal i ∧ vertical (i+1)) ∨ (vertical i ∧ horizontal (i+1))) ∧
    (∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i → separated i j) ∧
    vertex 0 = (0,0) ∧ vertex 5 = (2,2) ∧ vertex 6 = (2,0) ∧ vertex 9 = (0,2) := by
  sorry

end OMA.S_mse_123313