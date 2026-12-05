import Mathlib
/-! # Mapping into a geometric realization
https://mathoverflow.net/questions/68470

Even taking the target to be the singular complex of a discrete two-point space
(a Kan complex) does not suffice.
-/
open CategoryTheory
namespace OMA.S_mo_68470

theorem main : ∃ (X : TopCat.{0}) (f : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj (TopCat.of Bool)),
    ¬ ∃ g : X ⟶ SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Bool)),
      ContinuousMap.Homotopic (SSet.toTop.map f).hom ((sSetTopAdj.counit.app X ≫ g).hom) := by sorry

end OMA.S_mo_68470
