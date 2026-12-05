import Mathlib

/-!
# Factoring Finite Morphisms through Open Immersions

Source: https://mathoverflow.net/questions/325004
Credit: @thomasfredrickson

The question: let `X --f--> Y --g--> Z` be morphisms of schemes with `g ∘ f` finite, where `Z` is
affine and `f` is an open immersion of an affine open subscheme of `Y`. In the case where `Y` and `Z`
are irreducible varieties, does `X` being finite over `Z` force `X = Y`, i.e. is `f` necessarily an
isomorphism?

Formalization notes:
* An irreducible variety over a field `k` is a scheme with a structure morphism to `Spec k` that is
  integral (reduced and irreducible), separated, of finite type (locally of finite type and
  quasi-compact). The field `k` is arbitrary (this includes the algebraically closed case).
* `g` is a morphism of varieties, i.e. a `k`-morphism: `g ≫ sZ = sY`.
* `f : X ⟶ Y` is an open immersion with `X` affine, i.e. `X` is (isomorphic to) an affine open
  subscheme of `Y`; "`f` is an isomorphism" means `X` is all of `Y`.
* The open subscheme `X` is assumed nonempty: the empty open subscheme is trivially finite over `Z`
  and is never all of the (nonempty) irreducible `Y`, so it is the degenerate case the question
  implicitly excludes.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_325004

theorem main :
    ∀ (k : Type u) [Field k] (X Y Z : Scheme.{u})
      (sY : Y ⟶ Spec (CommRingCat.of k)) (sZ : Z ⟶ Spec (CommRingCat.of k))
      [IsIntegral Y] [IsSeparated sY] [LocallyOfFiniteType sY] [QuasiCompact sY]
      [IsIntegral Z] [IsSeparated sZ] [LocallyOfFiniteType sZ] [QuasiCompact sZ] [IsAffine Z]
      (g : Y ⟶ Z), g ≫ sZ = sY →
      ∀ (f : X ⟶ Y) [IsOpenImmersion f] [IsAffine X] [Nonempty X],
        IsFinite (f ≫ g) → IsIso f := by
  sorry

end OMA.S_mo_325004
