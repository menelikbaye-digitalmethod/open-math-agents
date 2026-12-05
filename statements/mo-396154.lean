import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# Unbounded derived Nakayama lemma

Source: https://mathoverflow.net/questions/396154

For a commutative local ring, consider any integer-indexed complex of modules whose
homology is finitely generated in each degree. Does vanishing after derived extension
of scalars to the residue field imply that the complex is acyclic?

We use cohomological indexing. Derived extension of scalars is computed by applying
ordinary extension of scalars to a K-projective replacement. The predicate below
expresses that this computation gives an acyclic complex.
-/

universe u

namespace OMA.S_mo_396154

open CategoryTheory

/-- Vanishing of the derived tensor product with the residue field. -/
def DerivedResidueAcyclic (R : Type u) [CommRing R] [IsLocalRing R]
    (X : CochainComplex (ModuleCat.{u} R) ℤ) : Prop :=
  ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ X),
    P.IsKProjective ∧ QuasiIso f ∧
      (((ModuleCat.extendScalars (IsLocalRing.residue R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).Acyclic

theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R]
      (X : CochainComplex (ModuleCat.{u} R) ℤ),
      (∀ n, Module.Finite R (X.homology n)) →
      DerivedResidueAcyclic R X →
      X.Acyclic := by
  sorry

end OMA.S_mo_396154
