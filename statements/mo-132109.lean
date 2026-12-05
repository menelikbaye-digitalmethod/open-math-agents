import Mathlib

/-!
# MathOverflow 132109: quasi-isomorphisms detected by projectives

Source: https://mathoverflow.net/questions/132109
Credit: Sudharsan Rajendiran

Let `A` be an abelian category with enough projectives. The asker asks whether a morphism of chain
complexes `f : X → Y` in `A` is a quasi-isomorphism if and only if `A(P, f) : A(P, X) → A(P, Y)` is a
quasi-isomorphism of complexes of abelian groups for every projective object `P`, and expects this
to hold (so that the projective model structure has the quasi-isomorphisms as weak equivalences and
localises to the usual derived category). We state the positive answer.

Conventions: complexes are `HomologicalComplex A c` for an arbitrary complex shape `c` (this
includes chain complexes indexed by `ℕ` or `ℤ`); `A(P, -)` is the additive functor
`preadditiveCoyoneda.obj (op P)` applied degreewise via `Functor.mapHomologicalComplex`. For
definiteness the category is taken with objects and morphisms in `Type`.
-/

namespace OMA.S_mo_132109

open CategoryTheory

theorem main :
    ∀ (A : Type) [Category.{0} A] [Abelian A] [EnoughProjectives A] (ι : Type)
      (c : ComplexShape ι) (X Y : HomologicalComplex A c) (f : X ⟶ Y),
      QuasiIso f ↔ ∀ (P : A), Projective P →
        QuasiIso (((preadditiveCoyoneda.obj (Opposite.op P)).mapHomologicalComplex c).map f) := by
  sorry

end OMA.S_mo_132109
