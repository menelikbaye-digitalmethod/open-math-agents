import Mathlib

/-! Source: https://mathoverflow.net/questions/180789 -/

namespace OMA.S_mo_180789

open CategoryTheory AlgebraicGeometry

/-- A criterion in terms of the induced map on functors of points.
Every component is injective, and every compatible generic-point lift
over a valuation ring extends over the entire valuation ring. -/
theorem main : ∀ {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f] [LocallyOfFiniteType f],
    IsClosedImmersion f ↔
      (∀ T : Scheme, Function.Injective (fun g : T ⟶ X => g ≫ f)) ∧
      ValuativeCriterion.Existence f := by sorry

end OMA.S_mo_180789
