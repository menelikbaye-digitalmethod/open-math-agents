import Mathlib

/-!
# Two colors for the cubic lattice face-neighbor graph

For the standard cubic lattice ℤᵈ in the question, color a lattice point
by the parity of the sum of its coordinates. Points whose Voronoi cubes
share a facet differ by ±1 in one coordinate and agree in the others; this
theorem proves that such points receive different colors. Thus two colors
suffice for this special lattice in every dimension. The geometric
identification of facet neighbors is not formalized here.

Source: https://mathoverflow.net/questions/130105
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_130105

theorem main : ∀ (n : ℕ) (x y : Fin n → ℤ),
    (∃ j : Fin n, (x j = y j + 1 ∨ y j = x j + 1) ∧ ∀ i ≠ j, x i = y i) →
    (∑ i : Fin n, x i) % 2 ≠ (∑ i : Fin n, y i) % 2 := by sorry

end OMA.S_mo_130105