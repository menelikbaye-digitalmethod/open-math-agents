import Mathlib

/-!
# MathOverflow 180510

Source: https://mathoverflow.net/questions/180510

The category of locales is not regular: the pullback of a regular
epimorphism need not be a regular epimorphism. In every counterexample
the author knows, that pullback is still an epimorphism. The question
is whether every regular epimorphism of locales is a stable
epimorphism, i.e. whether every pullback of a regular epimorphism is
an epimorphism.

Equivalently (as the post reformulates it): if `f : A → B` is a
regular monomorphism of frames and `g : A → C` is any frame morphism,
is the induced map `C → B ⊗_A C` a monomorphism?

Pullbacks of locales always exist (they are the tensor product of
frames). Mathlib may not yet record a `HasPullbacks Locale` instance,
so the statement is phrased for any pullback that exists; that is
equivalent.
-/

open CategoryTheory Limits

namespace OMA.S_mo_180510

universe u

/-- Is every regular epimorphism of locales a stable epimorphism? -/
theorem main :
    ∀ {X Y Z : Locale.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (_ : RegularEpi f)
      [HasPullback f g], Epi (pullback.fst f g) := by
  sorry

end OMA.S_mo_180510
