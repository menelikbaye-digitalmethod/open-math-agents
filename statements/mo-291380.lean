import Mathlib

/-!
# Longest Path in a Directed Graph with Specified Number of Edges

Source: https://mathoverflow.net/questions/291380
Credit: @marcusbuffett
-/

namespace OMA.S_mo_291380

open scoped BigOperators

/-- A family of dense connected graphs whose average shortest-path
distance is linear in the number of vertices. The left half spans a
clique, so the edge count is quadratic. Taking both orientations of
every edge gives strongly connected digraphs with the same distances.
The inequality multiplies out the denominator of the average over
independently uniform ordered choices of the two vertices. -/
theorem main :
    ∀ m : ℕ, 0 < m → ∃ G : SimpleGraph (Fin m ⊕ Fin m), G.Connected ∧
      (∀ i j : Fin m, i ≠ j → G.Adj (.inl i) (.inl j)) ∧
      m * (2*m)^2 ≤ 8 * ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, G.dist u v := by
  sorry

end OMA.S_mo_291380
