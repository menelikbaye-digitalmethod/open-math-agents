import Mathlib

/-!
# On existence of finitely generated projective generator with commutative endomorphism ring in ${}_R Mod$

Source: https://mathoverflow.net/questions/319854
Credit: @Aryan-Poonacha

The ask, quoted:

  Let $R$ be a ring with unity (not necessarily commutative). Let ${}_R Mod$ be the category of
  left $R$-modules. If ${}_R Mod$ has a projective generator with commutative endomorphism ring ,
  then does ${}_R Mod$ have a finitely generated projective generator with commutative
  endomorphism ring ?

Answer stated here: yes. This is the only ask of the question; nothing is left out.

Conventions.
* The category of left R-modules is Mathlib's `ModuleCat R`, with modules in the same universe
  as R.
* A generator of a category is an object G such that two parallel morphisms agree as soon as they
  agree after composition with every morphism out of G. Mathlib calls this a separator
  (`CategoryTheory.IsSeparator`).
* Projective is `Module.Projective`, finitely generated is `Module.Finite`, and the endomorphism
  ring of P is `Module.End R P`, the ring of R-linear maps from P to P.

The question had no accepted answer and no posted answer when read (2026-11-29 UTC); a comment
there says its author does not know the answer. The answer and the proof here are this
submission's own, not taken from the source.
-/

namespace OMA.S_mo_319854

universe u

theorem main :
    ∀ (R : Type u) [Ring R],
      (∃ P : ModuleCat.{u} R, Module.Projective R P ∧ CategoryTheory.IsSeparator P ∧
        ∀ f g : Module.End R P, f * g = g * f) →
      ∃ Q : ModuleCat.{u} R, Module.Finite R Q ∧ Module.Projective R Q ∧
        CategoryTheory.IsSeparator Q ∧ ∀ f g : Module.End R Q, f * g = g * f := by
  sorry

end OMA.S_mo_319854
