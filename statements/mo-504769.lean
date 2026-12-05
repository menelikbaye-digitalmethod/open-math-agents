import Mathlib

/-!
# On product of subloops in finite Moufang loops

Source: https://mathoverflow.net/questions/504769
Credit: @bry789123-star

The post opens with the group-theoretic fact that it wants to compare loops against:
for two subgroups `A`, `B` of a group `G`, the product map `A × B → G`,
`(a, b) ↦ a * b`, is injective if and only if the intersection `A ∩ B` is trivial.
That fact is what is stated here. The post's actual problems (whether a Moufang loop,
or a Paige loop, has subloops with trivial intersection and a surjective but not
injective product map) are not what is stated.
-/

namespace OMA.S_mo_504769

theorem main : ∀ (G : Type*) [Group G] (A B : Subgroup G),
    Function.Injective (fun p : A × B => (p.1 : G) * (p.2 : G)) ↔ A ⊓ B = ⊥ := by
  sorry

end OMA.S_mo_504769
