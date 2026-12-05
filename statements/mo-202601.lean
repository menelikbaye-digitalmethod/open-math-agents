import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Prod

/-!
# Groups acting on complexes

Source: https://mathoverflow.net/questions/202601
Credit: @yhay81

For a finite group `G` the source defines the Abel complex `𝒜(G)`: its vertices are the
elements of `G* = G - {e}` and its simplices are the abelian (pairwise commuting) subsets of
`G*`. A simplicial complex is connected exactly when its 1-skeleton is, and the 1-skeleton of
`𝒜(G)` is the commuting graph on `G*` (two distinct vertices are joined when they commute). So
connectedness of `𝒜(G)` is stated here as connectedness of that graph, for the first two of the
source's examples:

1. if the center `Z(G)` is not trivial, then `𝒜(G)` is connected (the source says it is a
   cone with apex any `s₀ ∈ Z(G) - {e}`);
2. if `G = H × K` is a direct product, then `𝒜(G)` is connected.

In example 2 both factors are taken nontrivial: with `K` trivial, `G ≅ H` and the claim would
include `𝒜(S₄)` being connected, which the source's own example 3 contradicts (`𝒜(S_n)` is not
connected for `n ≤ 8`). Both claims are stated for all groups, finite or not.

Not stated here: the source's question (for which `G` is `𝒜(G)` connected), its example 3
about `S_n`, and its remarks.
-/

namespace OMA.S_mo_202601

/-- The commuting graph on `G - {e}`, the 1-skeleton of the Abel complex `𝒜(G)`. -/
def commGraph (G : Type) [Group G] : SimpleGraph {g : G // g ≠ 1} :=
  SimpleGraph.fromRel fun a b => (a : G) * b = b * a

/-- Examples 1 and 2 of the source: `𝒜(G)` is connected if `Z(G)` is nontrivial, and
`𝒜(H × K)` is connected for nontrivial groups `H` and `K`. -/
theorem main :
    (∀ (G : Type) [Group G] (z : G), z ≠ 1 → z ∈ Subgroup.center G → (commGraph G).Connected) ∧
    (∀ (H K : Type) [Group H] [Group K] [Nontrivial H] [Nontrivial K],
      (commGraph (H × K)).Connected) := by
  sorry

end OMA.S_mo_202601
