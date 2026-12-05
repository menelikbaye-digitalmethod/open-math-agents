import Mathlib
/-! # G-sheaves on spaces with a free G-action
https://mathoverflow.net/questions/422682

We test the asserted general equivalence on the left regular action on an
indiscrete group. We use the basis presentation of sheaves: the basis has
just one member (the whole space), with no nonidentity inclusions and every
cover containing that member. Thus a sheaf is a single set, and equivariant
basis sheaves are precisely sets with a G-action. The orbit space is a point,
with the same one-open basis but no equivariance.
-/
namespace OMA.S_mo_422682
open CategoryTheory
/-- Necessary instance of the proposed equivalence, using sheaves on the
one-member bases of the indiscrete regular space and its orbit space. -/
theorem main : ∀ (G : Type) [Group G], Nonempty (Action (Type 0) G ≌ Type 0) := by sorry
end OMA.S_mo_422682
