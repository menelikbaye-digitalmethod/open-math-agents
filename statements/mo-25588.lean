import Mathlib

/-!
# Free monad or monad defined from an adjunction.

Source: https://mathoverflow.net/questions/25588
Credit: @Aryan-Poonacha

Can the endofunctor $R$ have the form of an adjunction (for example between
a free and a forgetful functor) in the first definition?
In a comment of 2010-05-23 the questioner user6250 explains this means $R=GF$
with $F$ left adjoint to $G$. The free monad has the usual unique factorization
through a map of monads. The subsequent requests for a general criterion and
a description of the relationship are left out.

There was no accepted answer on 2026-11-29. David White answered the first
question affirmatively on 2013-01-12. Only the Lean formalization is this
submission's own.
-/

namespace OMA.S_mo_25588

open CategoryTheory

theorem main :
    ∃ (X Y : Cat.{0,0}) (F : X ⥤ Y) (G : Y ⥤ X),
      Nonempty (F ⊣ G) ∧
      ∃ (T : CategoryTheory.Monad X) (p : F ⋙ G ⟶ T.toFunctor),
        ∀ (T' : CategoryTheory.Monad X) (q : F ⋙ G ⟶ T'.toFunctor),
          ∃! t : MonadHom T T', p ≫ t.toNatTrans = q := by
  sorry

end OMA.S_mo_25588
