import Mathlib
/-! # Relative group homology: exactness at the homogeneous one-chains
https://mathoverflow.net/questions/352118
-/
namespace OMA.S_mo_352118
universe u
variable {G : Type u} [Group G]
abbrev Edges (G : Type u) := FreeAbelianGroup (G × G)
abbrev Cosets (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)
def coset (H : Subgroup G) (g : G) : Cosets H := Quotient.mk _ g
def edge (x y : G) : Edges G := FreeAbelianGroup.of (x,y)
/-- The degree-one differential in homogeneous coordinates: the translated H-edges and the negative triangle boundaries. -/
noncomputable def delta (H : Subgroup G) : FreeAbelianGroup ((H × G) ⊕ (G × G × G)) →+ Edges G :=
  FreeAbelianGroup.lift (Sum.elim (fun p => edge (p.1.val * p.2) p.2) (fun p => -edge p.2.1 p.2.2 + edge p.1 p.2.2 - edge p.1 p.2.1))
/-- The composite of the boundary with projection onto right cosets, viewed in the ambient permutation module containing the augmentation kernel. -/
noncomputable def boundary (H : Subgroup G) : Edges G →+ FreeAbelianGroup (Cosets H) :=
  FreeAbelianGroup.lift (fun p => FreeAbelianGroup.of (coset H p.2) - FreeAbelianGroup.of (coset H p.1))
theorem main : ∀ {G : Type u} [Group G] (H : Subgroup G), (delta H).range = (boundary H).ker := by sorry
end OMA.S_mo_352118
