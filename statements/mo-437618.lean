import Mathlib

/-!
# MathOverflow 437618

Source: https://mathoverflow.net/questions/437618

Let `X` be an algebraic space which is integral, noetherian,
separated, two-dimensional and regular. Is `X` always a scheme?

This is Question 1 of the post. Question 2 (if `X` is a scheme, does
it have an ample invertible sheaf?) and the later questions on
blow-ups and local triviality of invertible sheaves are not
formalized here.

The similar questions in dimension one have a positive answer, even
without regularity (Stacks Project tags 0ADD and 09NZ). Artin proved
a positive answer in the finite-type-over-a-field case. Comments on
the post do not settle the general case.

As in MathOverflow 379367, an algebraic space is a functor from
schemes that is an étale sheaf, for which the pullback of any two
maps from schemes is a scheme, and which admits an étale surjection
from a scheme. Quasi-separatedness is not assumed a priori;
separatedness is imposed separately, as in the post, by asking that
the diagonal be a closed immersion.

The remaining properties are imposed via an étale scheme cover:
`X` is integral, noetherian, regular and two-dimensional when it
admits an étale surjection from a scheme with those properties.
(Étale surjections preserve these attributes on locally noetherian
algebraic spaces.) A scheme is regular when every stalk is a regular
local ring. Dimension is the topological Krull dimension of the
underlying space of the cover.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology

namespace OMA.S_mo_437618

universe u

/-- The unique scheme morphism corresponding to a morphism of
representable étale presheaves. -/
noncomputable def schemeHomOfYoneda {P T : Scheme.{u}}
    (φ : yoneda.obj P ⟶ yoneda.obj T) : P ⟶ T :=
  Yoneda.fullyFaithful.preimage φ

/-- The pullback of any two morphisms from schemes into `F` is
representable by a scheme. -/
def HasRepresentableSchemePullbacks (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∀ (A B : Scheme.{u}) (f : yoneda.obj A ⟶ F) (g : yoneda.obj B ⟶ F),
    ∃ (P : Scheme.{u}), Nonempty (yoneda.obj P ≅ pullback f g)

/-- There is an étale surjection from a scheme onto `F`. -/
def HasEtaleSchemeCover (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∃ (Y : Scheme.{u}) (π : yoneda.obj Y ⟶ F),
    Epi π ∧
      ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P : Scheme.{u})
        (e : yoneda.obj P ≅ pullback π h),
        Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h))

/-- An algebraic space, without a quasi-separatedness hypothesis. -/
def IsAlgebraicSpace (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  Presheaf.IsSheaf Scheme.etaleTopology F ∧
    HasRepresentableSchemePullbacks F ∧
      HasEtaleSchemeCover F

/-- `F` is represented by a scheme. -/
def IsRepresentableByScheme (F : Scheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (X : Scheme.{u}), Nonempty (F ≅ yoneda.obj X)

/-- The diagonal of `F` is a closed immersion: for maps from schemes
`A` and `B`, the comparison map from `A ×_F B` to `A × B` is a closed
immersion of schemes. -/
def IsSeparatedAlgebraicSpace (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∀ (A B : Scheme.{u}) (f : yoneda.obj A ⟶ F) (g : yoneda.obj B ⟶ F),
    ∃ (P : Scheme.{u}) (e : yoneda.obj P ≅ pullback f g),
      IsClosedImmersion
        (prod.lift (schemeHomOfYoneda (e.hom ≫ pullback.fst f g))
          (schemeHomOfYoneda (e.hom ≫ pullback.snd f g)))

/-- A scheme is regular when every stalk is a regular local ring. -/
def IsRegularScheme (X : Scheme) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- `Y` is an integral, noetherian, regular, two-dimensional scheme. -/
def IsIntegralNoetherianRegularSurface (Y : Scheme) : Prop :=
  IsIntegral Y ∧ IsNoetherian Y ∧ IsRegularScheme Y ∧ topologicalKrullDim Y = 2

/-- `F` admits an étale surjection from a scheme satisfying `P`. -/
def HasEtaleSchemeCoverSatisfying (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] (P : Scheme.{u} → Prop) : Prop :=
  ∃ (Y : Scheme.{u}) (π : yoneda.obj Y ⟶ F),
    Epi π ∧
      (∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P' : Scheme.{u})
        (e : yoneda.obj P' ≅ pullback π h),
          Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h))) ∧
        P Y

/-- An integral, noetherian, separated, regular, two-dimensional
algebraic space is a scheme. -/
theorem main :
    ∀ (F : Scheme.{u}ᵒᵖ ⥤ Type u)
      [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)],
      IsAlgebraicSpace F →
        IsSeparatedAlgebraicSpace F →
          HasEtaleSchemeCoverSatisfying F IsIntegralNoetherianRegularSurface →
            IsRepresentableByScheme F := by
  sorry

end OMA.S_mo_437618
