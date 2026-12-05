import Mathlib.AlgebraicGeometry.Morphisms.Immersion

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_316655

universe u

/-- Assertion 3 of https://mathoverflow.net/questions/316655 for schemes.
Mathlib's `IsPreimmersion` means that the underlying map is a topological embedding
and every stalk map is surjective. The factorization expresses the Stacks definition
of immersion (Tag 01IO), as in Mathlib's `IsImmersion.isImmersion_iff_exists`. -/
theorem main : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsPreimmersion f →
    ((∃ (Z : Scheme.{u}) (i : X ⟶ Z) (j : Z ⟶ Y),
      IsClosedImmersion i ∧ IsOpenImmersion j ∧ i ≫ j = f) ↔
      IsLocallyClosed (Set.range f)) := by
  sorry

end OMA.S_mo_316655
