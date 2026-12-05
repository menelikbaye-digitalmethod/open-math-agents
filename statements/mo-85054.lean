import Mathlib

/-!
# Maximum number of four-colorings of planar graphs of a given size

Source: https://mathoverflow.net/questions/85054

The question asks for an upper bound on the number of proper four-colorings in
a class of planar graphs, leaving the class, the notion of size, and whether
colors are considered modulo permutation open. One answer gives the exact count
for trees.

Formalization notes:
* The chosen class is finite trees, which are planar, and size is the number
  of vertices. Trees have at least one vertex.
* Colors are labeled by `Fin 4`. Each coloring is counted as a function, so
  permuting colors can give a distinct coloring.
* `main` states that the sharp upper bound on `n` vertices is
  `4 * 3 ^ (n - 1)`. The use of `IsGreatest` includes attainment for every
  positive `n`. A disproof would refute this sharp bound at some such size.
-/

namespace OMA.S_mo_85054

theorem main : ∀ n : ℕ, 0 < n →
    IsGreatest {k : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsTree ∧ k = Nat.card (G.Coloring (Fin 4))}
      (4 * 3 ^ (n - 1)) := by
  sorry

end OMA.S_mo_85054
