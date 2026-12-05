import Mathlib

/-!
# Index of maximal subgroups of subgroups

Source: https://mathoverflow.net/questions/346410
Credit: @petepp2

Let `G` be a finitely generated group such that every maximal subgroup of `G` has finite index,
and let `H ≤ G` be a finitely generated subgroup. Must every maximal subgroup of `H` have finite
index?

We state the positive answer as asked. A maximal subgroup is a coatom of the subgroup lattice.
-/

namespace OMA.S_mo_346410

/-- MathOverflow 346410: if every maximal subgroup of a finitely generated group `G` has finite
index, then the same holds for every finitely generated subgroup `H` of `G`. -/
theorem main : ∀ (G : Type) [Group G], Group.FG G →
    (∀ M : Subgroup G, IsCoatom M → M.FiniteIndex) →
    ∀ H : Subgroup G, H.FG → ∀ M : Subgroup H, IsCoatom M → M.FiniteIndex := by
  sorry

end OMA.S_mo_346410
