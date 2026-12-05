import Mathlib

/-!
# Is there a natural homotopy inverse to the map $∣Sing(X)∣\rightarrow X$

Source: https://mathoverflow.net/questions/323012 (safety stegosaurus, 11 February 2019)
Credit: @sobrien032

Is there a natural homotopy inverse? Said differently, is there a natural transformation
$\text {Id} \Rightarrow∣Sing(-)∣$ consisting of homotopy inverses to the $\epsilon_X$’s?

`main` states the affirmative answer.

* The domain is the full category of Hausdorff spaces admitting a CW structure, with all
  continuous maps. Mathlib tests for a CW structure on the whole space via
  `Topology.CWComplex Set.univ`. This includes arbitrary dimensions and cell sets.
* Write the transformation after inclusion `incl : CWSpaces ⥤ TopCat`. Full faithfulness of
  this inclusion makes the statement equivalent to one in CW spaces, using the usual
  CW structure of a geometric realization. This lets us use Mathlib's realization functor
  `SSet.toTop` directly. `TopCat.toSSet` is the singular simplicial set functor, and
  `sSetTopAdj.counit` is the specified evaluation map ε.
* Naturality is equality of continuous maps. For each object, both composites must be
  homotopic to the corresponding identities through ordinary continuous homotopies.
  The background fact that ε is a homotopy equivalence on each CW space is not an
  additional claim of the question. All requested content is included.
-/

namespace OMA.S_mo_323012

open CategoryTheory

universe u

/-- The property of being a CW space with the usual Hausdorff convention. -/
def isCW : ObjectProperty TopCat.{u} :=
  fun X => T2Space X ∧ Nonempty (Topology.CWComplex (Set.univ : Set X))

abbrev CWSpaces := isCW.{u}.FullSubcategory

abbrev incl : CWSpaces.{u} ⥤ TopCat.{u} := isCW.{u}.ι

noncomputable abbrev realizedSingular : CWSpaces.{u} ⥤ TopCat.{u} :=
  incl ⋙ TopCat.toSSet ⋙ SSet.toTop

/-- The canonical evaluation map from the realization of the singular simplicial set. -/
noncomputable def evaluation (X : CWSpaces.{u}) :
    realizedSingular.obj X ⟶ incl.obj X :=
  sSetTopAdj.counit.app (incl.obj X)

theorem main : ∃ η : incl.{u} ⟶ realizedSingular.{u}, ∀ X : CWSpaces.{u},
    (η.app X ≫ evaluation X).hom.Homotopic (ContinuousMap.id _) ∧
      (evaluation X ≫ η.app X).hom.Homotopic (ContinuousMap.id _) := by
  sorry

end OMA.S_mo_323012
