import Mathlib

/-!
# A homogeneous inclusion with a unique intermediate subgroup is not in a simple group

Source: https://mathoverflow.net/questions/162643
Credit: @zarnab222-dev

The source considers a group G with a subgroup H such that there is a unique (non-trivial) intermediate
subgroup K (H < S < G implies S = K) and (H in K) ~ (K in G), meaning that the inclusions
(H/H_K in K/H_K) and (K/K_G in G/K_G) are isomorphic, with H_K the normal core of H in K. It states the
Remark: G can't be a finite simple group. This states that remark for every finite group G.
Conventions: H_K is the normal core of H viewed as a subgroup of K; an isomorphism of inclusions is a
group isomorphism K/H_K -> G/K_G carrying the image of H onto the image of K.
-/

namespace OMA.S_mo_162643

theorem main : ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H < K → K < ⊤ →
    (∀ S : Subgroup G, H < S → S < ⊤ → S = K) →
    (∃ φ : (K ⧸ (H.subgroupOf K).normalCore) ≃* (G ⧸ K.normalCore),
      ((H.subgroupOf K).map (QuotientGroup.mk' (H.subgroupOf K).normalCore)).map φ.toMonoidHom =
        K.map (QuotientGroup.mk' K.normalCore)) →
    ¬ IsSimpleGroup G := by
  sorry

end OMA.S_mo_162643
