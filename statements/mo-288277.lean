import Mathlib
/-! # Kottwitz's vertical map
https://mathoverflow.net/questions/288277

Root-datum description: for the cocharacter lattice L of a maximal torus of H,
L is the character lattice of the dual torus. Restriction to the dual center
kills the roots of the dual group (the coroots of H); restriction to its
inertia-fixed subgroup further imposes i•x=x. Thus the presentation below is
X*(Z(Ĥ)^I), including its torsion. For a z-extension the projection of tori
induces p on cocharacters and carries corresponding coroots to one another.
We give the functorial formula in the generality of equivariant lattice maps
preserving coroots, not requiring the extra conditions on the central kernel.
-/
namespace OMA.S_mo_288277
def relations {L : Type*} [AddCommGroup L] (I : Type*) [Group I] [DistribMulAction I L] (R : Set L) : AddSubgroup L :=
  AddSubgroup.closure (R ∪ {y | ∃ (i : I) (x : L), y = i • x - x})
/-- The vertical arrow is uniquely specified by projecting a representative cocharacter. -/
theorem main : ∀ {I L : Type*} [Group I] [AddCommGroup L] [DistribMulAction I L]
    {L' : Type*} [AddCommGroup L'] [DistribMulAction I L']
    (R' : Set L') (R : Set L) (p : L' →+ L)
    (_ : ∀ i : I, ∀ x, p (i • x) = i • p x) (_ : Set.MapsTo p R' R),
    ∃! v : (L' ⧸ relations I R') →+ (L ⧸ relations I R),
      ∀ x : L', v (QuotientAddGroup.mk' _ x) = QuotientAddGroup.mk' _ (p x) := by sorry
end OMA.S_mo_288277
