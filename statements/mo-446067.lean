import Mathlib
/-! # What is a quasi-isomorphism of complexes of vector bundles?
Source: https://mathoverflow.net/questions/446067

The complexes are interpreted as complexes of sheaves of sections, and restriction
of their homology to a point is interpreted as taking a stalk. In this interpretation
the answer is yes: a map is a quasi-isomorphism exactly when every induced map on
homology stalks is an isomorphism. This holds for arbitrary sheaves of abelian groups,
not just sheaves of sections of vector bundles. In particular, no vector bundle
structure on the homology is needed. Stalks here are not vector-bundle fibers.
-/
namespace OMA.S_mo_446067
open CategoryTheory TopCat
universe u
theorem main : ∀ (X : TopCat.{u})
    (V W : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ) (f : V ⟶ W),
    QuasiIso f ↔ ∀ (i : ℤ) (x : X),
      IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (HomologicalComplex.homologyMap f i).hom) := by sorry
end OMA.S_mo_446067
