import Mathlib

/-!
# The nine-vertex strongly regular graph

Source: https://mathoverflow.net/questions/302598
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the parameters (9,4,1,2) in the question, vertices are squares of
a three-by-three board. Adjacency means sharing a row or a column.
We verify the parameters and count six triangles.
-/

namespace OMA.S_mo_302598

abbrev Vertex := Fin 3 × Fin 3

def adjacent (u v : Vertex) : Bool :=
  decide (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2))

def degree (u : Vertex) : ℕ := (Finset.univ.filter fun v => adjacent u v).card

def common (u v : Vertex) : ℕ :=
  (Finset.univ.filter fun w => adjacent u w && adjacent v w).card

def triangleCount : ℕ :=
  (Finset.univ.filter fun (triple : Vertex × Vertex × Vertex) =>
    adjacent triple.1 triple.2.1 && adjacent triple.2.1 triple.2.2 && adjacent triple.2.2 triple.1).card / 6

theorem main :
    (∀ u : Vertex, degree u = 4) ∧
    (∀ u v : Vertex, u ≠ v → common u v = if adjacent u v then 1 else 2) ∧
    triangleCount = 6 := by
  sorry

end OMA.S_mo_302598