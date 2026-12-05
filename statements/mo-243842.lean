import Mathlib

/-!
# Reversing the arrows-dual theorems

Source: https://mathoverflow.net/questions/243842
Credit: @yhay81

The question asks for examples of results that are true and easy while their honest duals are
harder or false. Its motivating example: "it is easy that each module is an image of projective
module (in fact free module) however it is surprisingly not so easy to prove that each module can
be embedded in an injective module".

Stated here: the two facts of that example, as a conjunction, for modules over an arbitrary ring
`R`: every module is the image of a free module `ι →₀ R`, and every module embeds into an injective
module (Mathlib's `Module.Injective`, Baer's notion).

Not stated here: the request for further examples of non-dual pairs, and the comments on
categories of comodules without enough projectives.
-/

namespace OMA.S_mo_243842

/-- Every module over a ring is a quotient of a free module and a submodule of an injective
module. -/
theorem main :
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      (∃ (ι : Type) (f : (ι →₀ R) →ₗ[R] M), Function.Surjective f) ∧
      (∃ (I : Type) (_ : AddCommGroup I) (_ : Module R I), Module.Injective R I ∧
        ∃ f : M →ₗ[R] I, Function.Injective f) := by
  sorry

end OMA.S_mo_243842
