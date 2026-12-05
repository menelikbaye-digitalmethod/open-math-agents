import Mathlib

/-!
Source: https://mathoverflow.net/questions/270095
Credit: @joaonevess

Question (quoted):
Question: What kind of natural functors are there between categories of
equivariant sheaves $Sh_G(X) \to Sh_H(Y)$?
Let $X$ and $Y$ as before. Every $G \times H$ equivariant sheaf on the product
$X \times Y$ gives a pair of natural functors
$Sh_G(X) \to Sh_H(Y)$ and $Sh_H(Y) \to Sh_G(X)$. And any interesting functors
between these categories is in fact of this type.
Is there a way to make this true?

The score-two answer gives the colimit-preserving correspondence by free
cocompletion. The group actions are right actions, written as left actions
of the opposite groups. On a discrete set a sheaf of sets is its family of
stalks. Equivariance gives transports along the action groupoid arrows,
so these sheaves are represented by presheaves on the action groupoid,
using inverse transport for contravariance. The action groupoid of the
product is the product of the two action groupoids: its arrows are exactly
pairs of action arrows. Thus K is the curried presheaf on the product and
K.flip exchanges the factors. Realizes says the functor preserves small
colimits and, on representable sheaves, is given by the kernel. Inversion
converts the corresponding kernel variable from contravariant to covariant
for this restriction. The statement treats both directions and uses the
same universe for the base sets, groups, stalks and small colimits.
-/

namespace OMA.S_mo_270095

open CategoryTheory Category Limits
open scoped MulOpposite

universe u

abbrev Presheaves (A : Type u) [Category.{u} A] := Aᵒᵖ ⥤ Type u

def Realizes {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]
    (K : Aᵒᵖ ⥤ Presheaves B) (L : Presheaves A ⥤ Presheaves B) : Prop :=
  PreservesColimitsOfSize.{u, u} L ∧
    Nonempty ((Groupoid.invEquivalence A).functor ⋙ K ≅ uliftYoneda.{u} ⋙ L)

theorem main :
    ∀ (G H X Y : Type u) [Group G] [Group H] [Finite G] [Finite H]
      [MulAction Gᵐᵒᵖ X] [MulAction Hᵐᵒᵖ Y],
    let A := ActionCategory Gᵐᵒᵖ X
    let B := ActionCategory Hᵐᵒᵖ Y
    (∀ K : Aᵒᵖ ⥤ Presheaves B,
      (∃ L, Realizes K L ∧ ∀ L', Realizes K L' → Nonempty (L' ≅ L)) ∧
      (∃ R, Realizes K.flip R ∧ ∀ R', Realizes K.flip R' → Nonempty (R' ≅ R))) ∧
    (∀ L : Presheaves A ⥤ Presheaves B, PreservesColimitsOfSize.{u, u} L →
      ∃ K : Aᵒᵖ ⥤ Presheaves B, Realizes K L) ∧
    (∀ R : Presheaves B ⥤ Presheaves A, PreservesColimitsOfSize.{u, u} R →
      ∃ K : Aᵒᵖ ⥤ Presheaves B, Realizes K.flip R) := by
  sorry

end OMA.S_mo_270095
