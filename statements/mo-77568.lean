import Mathlib

/-!
# MathOverflow 77568

Source: https://mathoverflow.net/questions/77568

Suppose `F` is a sheaf on the category of schemes in the fpqc
topology, has quasi-compact representable diagonal, and has an fpqc
cover by a scheme. Must `F` be an algebraic space? That is, must `F`
have an étale cover by a scheme?

The post notes that an fppf cover would already suffice, by Artin's
slice theorem, and that the analogous question for stacks has a
negative answer, by a "purely stacky" counterexample. A comment
clarifies that an "fpqc cover" means a morphism representable by
fpqc morphisms of schemes. Comments do not settle the question for
algebraic spaces; de Jong has a related blog post, also without a
complete answer here.

An fpqc morphism of schemes is taken to be a faithfully flat
quasi-compact morphism, i.e. a flat, surjective and quasi-compact
morphism. The diagonal of `F` is representable when the pullback of
any two maps from schemes is a scheme, and quasi-compact when the
comparison map from that pullback to the product of the two schemes
is a quasi-compact morphism.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_77568

universe u

/-- A faithfully flat quasi-compact morphism of schemes. -/
def IsFpqcHom {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  Flat f ∧ QuasiCompact f ∧ Surjective f

/-- The unique scheme morphism corresponding to a morphism of
representable presheaves. -/
noncomputable def schemeHomOfYoneda {P T : Scheme.{u}}
    (φ : yoneda.obj P ⟶ yoneda.obj T) : P ⟶ T :=
  Yoneda.fullyFaithful.preimage φ

/-- The pullback of any two morphisms from schemes into `F` is
representable by a scheme. This is equivalent to the diagonal of `F`
being representable. -/
def HasRepresentableSchemePullbacks (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∀ (A B : Scheme.{u}) (f : yoneda.obj A ⟶ F) (g : yoneda.obj B ⟶ F),
    ∃ (P : Scheme.{u}), Nonempty (yoneda.obj P ≅ pullback f g)

/-- The diagonal of `F` is representable and quasi-compact. -/
def HasQuasiCompactRepresentableDiagonal (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∀ (A B : Scheme.{u}) (f : yoneda.obj A ⟶ F) (g : yoneda.obj B ⟶ F),
    ∃ (P : Scheme.{u}) (e : yoneda.obj P ≅ pullback f g),
      QuasiCompact
        (prod.lift (schemeHomOfYoneda (e.hom ≫ pullback.fst f g))
          (schemeHomOfYoneda (e.hom ≫ pullback.snd f g)))

/-- There is an fpqc surjection from a scheme onto `F`: a sheaf
epimorphism `yoneda.obj Y ⟶ F` such that every pullback along a map
from a scheme is (representable by) an fpqc morphism of schemes. -/
def HasFpqcSchemeCover (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∃ (Y : Scheme.{u}) (π : yoneda.obj Y ⟶ F),
    Epi π ∧
      ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P : Scheme.{u})
        (e : yoneda.obj P ≅ pullback π h),
        IsFpqcHom (schemeHomOfYoneda (e.hom ≫ pullback.snd π h))

/-- There is an étale surjection from a scheme onto `F`. -/
def HasEtaleSchemeCover (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)] : Prop :=
  ∃ (Y : Scheme.{u}) (π : yoneda.obj Y ⟶ F),
    Epi π ∧
      ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P : Scheme.{u})
        (e : yoneda.obj P ≅ pullback π h),
        Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h))

/-- An fpqc sheaf with quasi-compact representable diagonal and an
fpqc scheme cover admits an étale scheme cover. -/
theorem main :
    ∀ (F : Scheme.{u}ᵒᵖ ⥤ Type u)
      [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)],
      Presheaf.IsSheaf Scheme.fpqcTopology F →
        HasQuasiCompactRepresentableDiagonal F →
          HasFpqcSchemeCover F →
            HasEtaleSchemeCover F := by
  sorry

end OMA.S_mo_77568
