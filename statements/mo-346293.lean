import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Acyclic covers for the sheaf of holomorphic units

Source: https://mathoverflow.net/questions/346293 (Josh Lackman, 2019-11-18; CC BY-SA).
Credit: @Toolbloxindex

For a complex manifold with the sheaf of nonvanishing holomorphic functions, the question asks
"Does it have an acyclic cover?" The cover must consist of open sets on each of which, and on
each of whose finite intersections, all positive-degree cohomology groups of this sheaf vanish.

Conventions: The complex dimension is a natural number, and the manifold is Hausdorff and
second-countable, with Mathlib's smooth manifold structure over `ℂ` modeled on `Fin d → ℂ`.
Smoothness over `ℂ` is equivalent to holomorphy. The structure sheaf is Mathlib's
`smoothSheafCommRing` with values in `ℂ`, in the same Lean universe as the manifold.
Its section rings' units are written additively for sheaf cohomology. Sheafification
packages the units presheaf as a sheaf. The cover is a set of opens with supremum the
whole manifold. Intersections range over nonempty finite subfamilies, including singletons
and allowing empty resulting opens. Cohomology on each intersection is Mathlib's `Sheaf.H'`, in degrees `k + 1`
for `k : ℕ`, and vanishing means the group is subsingleton.

Not stated here: The question's proposed cover by Stein opens with contractible intersections,
its background statements about the structure sheaf and exponential sequence, and the answer
for complex dimension one.
-/

namespace OMA.S_mo_346293

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

/-- Send a commutative ring to its group of units, written additively. -/
noncomputable def unitsToAddCommGrp : CommRingCat ⥤ AddCommGrpCat where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The abelian sheaf of nonvanishing holomorphic functions on a complex manifold. -/
noncomputable def holomorphicUnits (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] :
    TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat).obj
    ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙ unitsToAddCommGrp)

theorem main :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],
      ∃ C : Set (Opens X), sSup C = ⊤ ∧
        ∀ S : Finset (Opens X), (S.Nonempty →
          (((↑S : Set (Opens X)) ⊆ C) →
            ∀ k : ℕ, Subsingleton ((holomorphicUnits d X).H' (k + 1) (S.inf id)))) := by
  sorry

end OMA.S_mo_346293
