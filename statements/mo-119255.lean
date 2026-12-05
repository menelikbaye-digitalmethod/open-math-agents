import Mathlib

/-!
# 'Almost-isomorphic' groups

Source: https://mathoverflow.net/questions/119255
Credit: @yhay81

The question considers pairs of non-isomorphic groups `G`, `H` such that each is an epimorphic
image of the other and each embeds into the other, and asks whether such pairs can be classified.
Along the way it says: obviously, groups forming such pairs can be neither Hopfian nor
co-Hopfian. A group is Hopfian if every surjective endomorphism is injective, and co-Hopfian if
every injective endomorphism is surjective.

Stated here is that claim: if `G` and `H` are not isomorphic, there are surjective homomorphisms
`G → H` and `H → G`, and injective homomorphisms `G → H` and `H → G`, then neither `G` nor `H` is
Hopfian or co-Hopfian. The request for a classification and the example
`C_∞ × F_2^∞`, `F_2^∞` given in the question are not stated.
-/

namespace OMA.S_mo_119255

/-- Every surjective endomorphism of `G` is injective. -/
def IsHopfian (G : Type) [Group G] : Prop :=
  ∀ φ : G →* G, Function.Surjective φ → Function.Injective φ

/-- Every injective endomorphism of `G` is surjective. -/
def IsCoHopfian (G : Type) [Group G] : Prop :=
  ∀ φ : G →* G, Function.Injective φ → Function.Surjective φ

theorem main :
    ∀ (G H : Type) [Group G] [Group H], IsEmpty (G ≃* H) →
      (∃ f : G →* H, Function.Surjective f) → (∃ g : H →* G, Function.Surjective g) →
      (∃ i : G →* H, Function.Injective i) → (∃ j : H →* G, Function.Injective j) →
      ¬ IsHopfian G ∧ ¬ IsCoHopfian G ∧ ¬ IsHopfian H ∧ ¬ IsCoHopfian H := by
  sorry

end OMA.S_mo_119255
