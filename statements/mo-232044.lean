import Mathlib

/-!
# The mapping-cone obstruction for a prescribed quasi-isomorphism

Source: https://mathoverflow.net/questions/232044
Credit: @marcusbuffett
-/

open CategoryTheory

namespace OMA.S_mo_232044

/-- The map itself extends to a homotopy equivalence exactly when its
mapping cone is contractible. This works without boundedness or
projectivity. Chain complexes are indexed cohomologically by reversing
the signs of the integer indices. -/
theorem main :
    ∀ (R : Type) [Ring R] (C D : CochainComplex (ModuleCat R) ℤ) (f : C ⟶ D),
      (∃ e : HomotopyEquiv C D, e.hom = f) ↔
        Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone f)) 0) := by
  sorry

end OMA.S_mo_232044
