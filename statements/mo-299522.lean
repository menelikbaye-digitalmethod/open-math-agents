import Mathlib

/-!
# Triangle-count vectors on three vertices
The question asks for graphs with specified triangle counts at each vertex.
For simple graphs on three vertices, the vector is either (0,0,0) or
(1,1,1). The definition counts unordered triangles by counting the two
orders of the other vertices and dividing by two.

Source: https://mathoverflow.net/questions/299522
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_299522

def triangles (E : Fin 3 → Fin 3 → Bool) (i : Fin 3) : ℕ :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun jk =>
    i ≠ jk.1 ∧ i ≠ jk.2 ∧ jk.1 ≠ jk.2 ∧
      E i jk.1 = true ∧ E jk.1 jk.2 = true ∧ E jk.2 i = true).card / 2

theorem main : ∀ E : Fin 3 → Fin 3 → Bool,
    (∀ i, E i i = false) → (∀ i j, E i j = E j i) →
    (∀ i, triangles E i = 0) ∨ (∀ i, triangles E i = 1) := by sorry

end OMA.S_mo_299522