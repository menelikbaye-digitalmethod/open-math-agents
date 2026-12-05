import Mathlib

namespace OMA.S_mo_268443

/-!
MathOverflow 268443, "Cospectral mate of rhombic dodecahedron"
(https://mathoverflow.net/questions/268443).

"As far as I know, it was previously unknown whether [the rhombic dodecahedron graph] is
determined by its spectrum. ... However, I have found a cospectral (with respect to adjacency
matrices) mate for this graph" (graph6 `M?????rrAiTOX_eO?`; the comments note that it arises from
the rhombic dodecahedron graph by Godsil–McKay switching).

The rhombic dodecahedron graph `A` has 14 vertices: `0,…,7` are the cube vertices (the binary
digits of `i` are its coordinates) and `8 + 2a + s` is the face centre on axis `a` with sign `s`; a
cube vertex is adjacent to the face centre `(a, s)` iff its `a`-th digit is `s` (24 edges, the
1-skeleton of the rhombic dodecahedron). `main` is the asker's claim: there is a simple graph on
14 vertices (adjacency matrix `B`) with the same adjacency characteristic polynomial that is not
isomorphic to `A` (no relabelling `σ` turns `B` into `A`), so the graph is not determined by its
spectrum.
-/

theorem main :
    let A : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
      if (i.val < 8 ∧ 8 ≤ j.val ∧ (i.val / 2 ^ ((j.val - 8) / 2)) % 2 = (j.val - 8) % 2) ∨
          (j.val < 8 ∧ 8 ≤ i.val ∧ (j.val / 2 ^ ((i.val - 8) / 2)) % 2 = (i.val - 8) % 2)
      then 1 else 0
    ∃ B : Matrix (Fin 14) (Fin 14) ℤ, B.IsSymm ∧ (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      (∀ i, B i i = 0) ∧ B.charpoly = A.charpoly ∧
      ¬ ∃ σ : Equiv.Perm (Fin 14), ∀ i j, B (σ i) (σ j) = A i j := by
  sorry

end OMA.S_mo_268443
