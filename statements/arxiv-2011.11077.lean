import Mathlib

/-!
# The radical quotient of a restricted bilinear form is a subquotient

Mikhail Khovanov and Louis-Hadrien Robert, *Conical SL(3) foams*,
the general bilinear-form lemma proved in Section 2.5, in the proof of Proposition 2.5.
https://arxiv.org/abs/2011.11077

For a submodule of a module with a bilinear form, its intersection with the
ambient radical is contained in the radical of the restricted form. Quotienting
by the intersection gives a module that embeds in the ambient radical quotient
and surjects onto the radical quotient of the restriction.
-/

namespace OMA.S_arxiv_2011_11077

theorem main :
    ∀ {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (B : W →ₗ[R] W →ₗ[R] R) (V : Submodule R W),
    let ambient := LinearMap.ker B
    let intersection := ambient.comap V.subtype
    let restricted := LinearMap.ker (B.compl₁₂ V.subtype V.subtype)
    (∃ f : (V ⧸ intersection) →ₗ[R] (W ⧸ ambient), Function.Injective f) ∧
    (∃ g : (V ⧸ intersection) →ₗ[R] (V ⧸ restricted), Function.Surjective g) := by
  sorry

end OMA.S_arxiv_2011_11077
