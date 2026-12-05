import Mathlib

/-!
Source: https://mathoverflow.net/questions/13136
Credit: @joaonevess

> Given a closed subset $Z \subset |\mathcal{F}|$ does there exist a closed subfunctor
> (possibly non-unique) $\mathcal{Z} \hookrightarrow \mathcal{F}$ so that
> $Z = |\mathcal{Z}|$ (as subsets of $|\mathcal{F}|$)?

A presheaf is a contravariant set-valued functor on schemes over the spectrum
of a field. Open and closed subfunctors are tested over each section on each
scheme, by representability of its pullback by an open or closed immersion.
The closed subset in the question is the complement of the set of points of
an open subfunctor, by the definition of the topology in the question.
Equality on points is written on all field-valued representatives. For open
and closed subfunctors, membership of a representative is invariant under
field extension: the pullback over a field is an open or closed subscheme
of its spectrum, hence either empty or the whole spectrum. Thus the
fieldwise condition tests the equality on the specified colimit of points.

The posted affirmative argument assumes that the reduced closed complement
commutes with arbitrary base change. The accompanying disproof uses the
presheaf of open subsets, with open subfunctor given by the whole open.
On the affine line, test the principal open $D(X)$. If a complementary
closed subfunctor existed, its representing closed subscheme would have to
contain every infinitesimal thickening of the origin, since each thickening
pulls $D(X)$ back to the empty open. Its defining ideal would then be zero.
It would contain the point $X=1$, which lies in $D(X)$.
-/

open CategoryTheory Opposite AlgebraicGeometry
open scoped Polynomial

namespace OMA.S_mo_13136

universe u

abbrev OverField (k : CommRingCat) := Over (Spec k)

abbrev Presheaf (k : CommRingCat.{u}) := (OverField k)ᵒᵖ ⥤ Type u

def RepresentedAt {k : CommRingCat} {F : Presheaf k} (S : Subfunctor F)
    {X : OverField k} (a : F.obj (op X)) {V : OverField k} (i : V ⟶ X) : Prop :=
  ∀ (Y : OverField k) (g : Y ⟶ X),
    F.map g.op a ∈ S.obj (op Y) ↔ ∃ h : Y ⟶ V, h ≫ i = g

def IsOpenSubfunctor {k : CommRingCat} {F : Presheaf k} (S : Subfunctor F) : Prop :=
  ∀ (X : OverField k) (a : F.obj (op X)), ∃ (V : OverField k) (i : V ⟶ X),
    IsOpenImmersion i.left ∧ RepresentedAt S a i

def IsClosedSubfunctor {k : CommRingCat} {F : Presheaf k} (S : Subfunctor F) : Prop :=
  ∀ (X : OverField k) (a : F.obj (op X)), ∃ (V : OverField k) (i : V ⟶ X),
    IsClosedImmersion i.left ∧ RepresentedAt S a i

theorem main :
    ∀ (k : CommRingCat.{0}) (_ : IsField k) (F : Presheaf k) (U : Subfunctor F),
      IsOpenSubfunctor U →
      ∃ Z : Subfunctor F, IsClosedSubfunctor Z ∧
        ∀ (K : CommRingCat) (_ : IsField K) (p : Spec K ⟶ Spec k)
          (a : F.obj (op (Over.mk p))),
          a ∈ Z.obj (op (Over.mk p)) ↔ a ∉ U.obj (op (Over.mk p)) := by
  sorry

end OMA.S_mo_13136
