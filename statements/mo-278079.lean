import Mathlib

/-!
# A criterion for a $G$-variety to be isomorphic to $G/H$

Source: https://mathoverflow.net/questions/278079 (Mikhail Borovoi, 6 August 2017)
Credit: @sobrien032

Under the stated transitivity and stabilizer assumptions, the two questions are:

> Question 1. Does if follow that $Y$ is canonically isomorphic, as a pointed $G$-variety, to $G/H$ ?

> Question 2. Does it follow that $\nu$ an isomorphism of varieties?

`main` states the affirmative answers to both questions.

* The base is an arbitrary algebraically closed field of characteristic zero. A variety
  is a reduced separated scheme of finite type over this field. Finite type is expressed
  by local finite type and quasi-compactness. Schemes and their morphisms over the field
  are taken in the slice over its spectrum. A rational point is a morphism from the
  terminal object of that slice.
* A linear algebraic group is presented in its equivalent form as an affine algebraic
  group. `GrpObj` supplies the algebraic group operations. `ConnectedSpace` means
  connected in the Zariski topology. The algebraic subgroup is a reduced algebraic group
  embedded by a closed immersion that preserves the group operations.
* A `Mod` object is an algebraic action of the group object, with a morphism on the
  fiber product over the field and the action laws. Its morphisms are equivariant
  morphisms over the field. The action on morphisms from the terminal object is the
  induced action on rational points. Transitivity is expressed as surjectivity of the
  orbit of the specified point. The exact stabilizer condition says that the rational
  points fixing it are precisely the image of the rational points of the subgroup.
* The pointed quotient `(X, x₀)` is specified by the exact stabilizer and Springer's
  universal property (Q). Stabilizer containment says each rational point of the
  subgroup fixes the point. In the classical variety convention this is equivalent to
  the subgroup acting trivially on that point, since the subgroup is reduced and its
  rational points detect equality of morphisms to a separated variety. Existence of
  the quotient is background invoked in the question and credited to Springer.
* The first conjunct gives the unique equivariant isomorphism taking `y₀` to `x₀`.
  The second says that the pointed equivariant morphism `ν : X ⟶ Y` given by (Q)
  has an inverse as a morphism over the field. It quantifies over any such `ν`
  because (Q) makes this morphism unique. The introductory request for a criterion
  is expressed by the two precise questions with their stated hypotheses.

The archived question discussion identifies T. A. Springer's
*Linear Algebraic Groups*, 2nd ed., Theorem 5.5.5 as settling both questions.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonoidalLeftAction

universe u

namespace OMA.S_mo_278079

/-- Schemes over the spectrum of the base field. -/
abbrev OverField (k : Type u) [Field k] := Over (Spec (.of k))

/-- The reduced, separated schemes of finite type over the base field. -/
structure IsVariety {k : Type u} [Field k] (X : OverField k) : Prop where
  reduced : IsReduced X.left
  separated : IsSeparated X.hom
  locallyOfFiniteType : LocallyOfFiniteType X.hom
  quasiCompact : QuasiCompact X.hom

variable {k : Type u} [Field k]

/-- Rational points of a scheme over the field. -/
abbrev Points (X : OverField k) := (𝟙_ (OverField k)) ⟶ X

/-- The subgroup is contained in the stabilizer of the point. -/
def Stabilizes {G H : OverField k} [GrpObj G]
    (i : H ⟶ G) {X : Mod (OverField k) G} (x : Points X.X) : Prop :=
  ∀ h : Points H, (h ≫ i) • x = x

/-- The specified stabilizer and the pointed universal property (Q). -/
def IsQuotient {G H : OverField k} [GrpObj G]
    (i : H ⟶ G) (X : Mod (OverField k) G) (x : Points X.X) : Prop :=
  (∀ g : Points G, g • x = x ↔ ∃ h : Points H, h ≫ i = g) ∧
  ∀ (Z : Mod (OverField k) G) (z : Points Z.X), IsVariety Z.X →
    Stabilizes i (X := Z) z → ∃! f : X ⟶ Z, x ≫ f.hom = z

/-- The two pointed homogeneous-space assertions. -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      (G H : OverField k) [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i],
      IsVariety G → IsAffine G.left → ConnectedSpace G.left →
      IsVariety H → IsClosedImmersion i.left →
      ∀ (Y X : Mod (OverField k) G) (y₀ : Points Y.X) (x₀ : Points X.X),
        IsVariety Y.X → IsVariety X.X →
        (∀ y : Points Y.X, ∃ g : Points G, g • y₀ = y) →
        (∀ g : Points G, g • y₀ = y₀ ↔ ∃ h : Points H, h ≫ i = g) →
        IsQuotient i X x₀ →
        (∃! e : Y ≅ X, y₀ ≫ e.hom.hom = x₀) ∧
        (∀ ν : X ⟶ Y, x₀ ≫ ν.hom = y₀ → IsIso ν.hom) := by
  sorry

end OMA.S_mo_278079
