import Mathlib

/-!
# Edge owners on the dodecahedron: positive and negative pairs

Source: https://arxiv.org/abs/2610.33975 (A Pythagoras Tree Grown from a Dodecahedron),
Theorem 8 (Section 7, Growing from every face).

The paper asks whether the dodecahedral Pythagoras tree can grow on all twelve faces at once.
In the one-child-per-edge reading, every one of the 30 edges of the regular dodecahedron gets an
owner, one of its two faces. Two edges of a face `F` that meet at a vertex of `F` form a positive
pair of `F` if `F` owns both, and a negative pair if `F` owns neither. Theorem 8: for every
choice of owners there are at least six positive and at least six negative pairs, and both
bounds are attained at once (some ownership has exactly six pairs of each kind). This is the
combinatorial part of the paper's answer to the twelve-faces question; the numerical clash
computation of Corollary 9 is not formalized here.

Formalization:
* The vertices of the dodecahedron are labelled `0, ..., 19` by the standard coordinates (with
  `φ` the golden ratio): 0 (1,1,1), 1 (1,1,-1), 2 (1,-1,1), 3 (1,-1,-1), 4 (-1,1,1),
  5 (-1,1,-1), 6 (-1,-1,1), 7 (-1,-1,-1), 8 (0,1/φ,φ), 9 (1/φ,φ,0), 10 (φ,0,1/φ),
  11 (0,1/φ,-φ), 12 (1/φ,-φ,0), 13 (φ,0,-1/φ), 14 (0,-1/φ,φ), 15 (-1/φ,φ,0), 16 (-φ,0,1/φ),
  17 (0,-1/φ,-φ), 18 (-1/φ,-φ,0), 19 (-φ,0,-1/φ).
  `face j k` is the `k`-th vertex of the `j`-th pentagonal face, in cyclic order.
* The `k`-th edge of face `j` (its slot `(j, k)`) joins `face j k` and `face j (k + 1)`.
  Every edge of the dodecahedron occupies exactly two slots, one on each of its faces.
* An ownership is `o : Fin 12 → Fin 5 → Bool`, where `o j k` means that face `j` owns its
  `k`-th edge; `IsOwnership o` says that the two slots of every edge get different values,
  i.e. every edge has exactly one owner among its two faces.
* Two edges of a pentagonal face meet at a vertex of the face exactly when they are consecutive,
  so the pairs of face `j` are the slot pairs `(j, k), (j, k + 1)`; positive and negative pairs
  are counted over all twelve faces.
-/

namespace OMA.S_arxiv_2610_33975

/-- The twelve pentagonal faces of the regular dodecahedron, as cyclic lists of vertices. -/
def face : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 8, 4, 15, 9], ![0, 9, 1, 13, 10], ![0, 8, 14, 2, 10], ![1, 9, 15, 5, 11],
    ![2, 10, 13, 3, 12], ![4, 8, 14, 6, 16], ![2, 12, 18, 6, 14], ![4, 15, 5, 19, 16],
    ![1, 11, 17, 3, 13], ![3, 12, 18, 7, 17], ![6, 16, 19, 7, 18], ![5, 11, 17, 7, 19]]

/-- The `k`-th edge of face `j`. -/
def edge (j : Fin 12) (k : Fin 5) : Sym2 (Fin 20) := s(face j k, face j (k + 1))

/-- `o` assigns to every edge exactly one owner among the two faces containing it. -/
def IsOwnership (o : Fin 12 → Fin 5 → Bool) : Prop :=
  ∀ j k j' k', (j, k) ≠ (j', k') → edge j k = edge j' k' → o j k ≠ o j' k'

/-- The number of positive pairs: consecutive edges of a face both owned by that face. -/
def posPairs (o : Fin 12 → Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin 12 × Fin 5 => o p.1 p.2 = true ∧ o p.1 (p.2 + 1) = true).card

/-- The number of negative pairs: consecutive edges of a face, neither owned by that face. -/
def negPairs (o : Fin 12 → Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin 12 × Fin 5 => o p.1 p.2 = false ∧ o p.1 (p.2 + 1) = false).card

/-- **Theorem 8.** Every ownership has at least six positive and at least six negative pairs,
and some ownership has exactly six of each. -/
theorem main :
    (∀ o : Fin 12 → Fin 5 → Bool, IsOwnership o → 6 ≤ posPairs o ∧ 6 ≤ negPairs o) ∧
      ∃ o : Fin 12 → Fin 5 → Bool, IsOwnership o ∧ posPairs o = 6 ∧ negPairs o = 6 := by
  sorry

end OMA.S_arxiv_2610_33975
