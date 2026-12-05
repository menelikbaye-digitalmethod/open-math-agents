import Mathlib

/-!
# Is a monad functor also known as a monad map?

Source: https://mathoverflow.net/questions/437473

The question compares Street's monad functor over the identity of a fixed category with
a map of monads on that category. It asks what data are needed and whether the unit
and multiplication require separate choices.

Formalization notes:
* The two monads `T` and `S` are on the same category `C`, as in the source question.
  The comparison `φ` is typed with the identity base functor on each side. Labels
  `T` and `S` follow the direction of the comparison, from `T` to `S`.
* `StreetLaws` gives the unit and multiplication diagrams componentwise. Functor
  composition and morphism composition are written in diagrammatic order.
* `MonadHom T S` is Mathlib's map of monads. The result says that the comparisons
  satisfying Street's diagrams are exactly the comparisons underlying such maps,
  and that their components uniquely determine the map.
-/

open CategoryTheory

namespace OMA.S_mo_437473

universe v u

def StreetLaws {C : Type u} [Category.{v} C] (T S : Monad C)
    (φ : (𝟭 C ⋙ T.toFunctor) ⟶ (S.toFunctor ⋙ 𝟭 C)) : Prop :=
  (∀ X : C, T.η.app X ≫ φ.app X = S.η.app X) ∧
    (∀ X : C, T.μ.app X ≫ φ.app X =
      T.map (φ.app X) ≫ φ.app (S.obj X) ≫ S.μ.app X)

theorem main : ∀ {C : Type u} [Category.{v} C] (T S : Monad C)
    (φ : (𝟭 C ⋙ T.toFunctor) ⟶ (S.toFunctor ⋙ 𝟭 C)),
    StreetLaws T S φ ↔ ∃! f : MonadHom T S, ∀ X : C, f.app X = φ.app X := by
  sorry

end OMA.S_mo_437473
