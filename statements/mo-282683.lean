import Mathlib

/-!
# Non-Boolean Eulerian interval of finite groups

Source: https://mathoverflow.net/questions/282683
-- Credit: @max-otc

The question asks whether the face lattice `P_4` of the square polytope, the smallest
non-Boolean Eulerian lattice, is the lattice of an interval `[H, G]` of subgroups of a finite
group `G`. The source shows that any such `(G, H)` has `|G : H| ≥ 135` and `|G| ≥ 512`, and
says that whether every lattice is an interval of finite groups is open.

Claim formalised: there exist a finite group `G` and a subgroup `H ≤ G` such that the
interval `[H, G]` of the subgroup lattice of `G` is order-isomorphic to `P_4`.

Conventions: the vertices of the square are `ZMod 4`, and its edges are the pairs
`{i, i + 1}`. `P4` is the set of faces ordered by inclusion: the empty face, the 4 vertices,
the 4 edges and the whole square. It has 10 elements.
-/

namespace OMA.S_mo_282683

/-- The face lattice of the square: the empty face, the vertices, the edges `{i, i+1}`
and the whole square, ordered by inclusion of vertex sets. -/
abbrev P4 : Type :=
  {s : Finset (ZMod 4) //
    s = ∅ ∨ (∃ i : ZMod 4, s = {i}) ∨ (∃ i : ZMod 4, s = {i, i + 1}) ∨ s = Finset.univ}

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o P4) := by
  sorry

end OMA.S_mo_282683
