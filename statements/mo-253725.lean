import Mathlib

/-! Original question: https://mathoverflow.net/questions/253725 -/
namespace OMA.S_mo_253725

/-- An abelian quotient with nilpotent kernel, stated via its normal subgroup. -/
def nilpotentByAbelian (G : Type*) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent N ∧ IsMulCommutative (G ⧸ N)

theorem main : ∀ (G : Type) [Group G], Group.IsNilpotent (commutator G) ↔ nilpotentByAbelian G := by
  sorry

end OMA.S_mo_253725
