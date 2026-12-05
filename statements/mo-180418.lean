import Mathlib

/-!
# Maximal inclusions of finite groups are indecomposable

Source: https://mathoverflow.net/questions/180418
Credit: @zarnab222-dev

The source calls two inclusions of finite groups equivalent, (A in B) ~ (C in D), if the inclusions
(A/A_B in B/A_B) and (C/C_D in D/C_D) are isomorphic, with A_B the normal core of A in B, and calls
(H in G) indecomposable if (H in G) ~ (H_1 x H_2 in G_1 x G_2) with H_i <= G_i implies H_i = G_i for
some i. It states: Examples: The maximal inclusions are indecomposable. This states that example: for
every finite group G and maximal subgroup H (a coatom of the subgroup lattice), (H in G) is
indecomposable. An isomorphism of inclusions is a group isomorphism G/H_G -> D/C_D carrying the image of
H onto the image of C; the groups G_1, G_2 range over finite groups in Type.
-/

namespace OMA.S_mo_180418

/-- The inclusions (A in G) and (C in D) are equivalent. -/
def Equiv' {G D : Type} [Group G] [Group D] (A : Subgroup G) (C : Subgroup D) : Prop :=
  ∃ φ : (G ⧸ A.normalCore) ≃* (D ⧸ C.normalCore),
    (A.map (QuotientGroup.mk' A.normalCore)).map φ.toMonoidHom = C.map (QuotientGroup.mk' C.normalCore)

/-- The inclusion (H in G) is indecomposable. -/
def Indecomposable {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (H₁ : Subgroup G₁)
    (H₂ : Subgroup G₂), Equiv' H (H₁.prod H₂) → H₁ = ⊤ ∨ H₂ = ⊤

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), IsCoatom H → Indecomposable H := by
  sorry

end OMA.S_mo_180418
