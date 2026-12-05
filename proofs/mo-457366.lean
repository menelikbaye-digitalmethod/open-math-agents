import OMAStatements.S_mo_457366
import Mathlib

open CategoryTheory OMA.S_mo_457366

private instance instShiftLinearBoundedDerived (R : Type _) [CommRing R] [IsNoetherianRing R]
    (n : ℤ) : (shiftFunctor (BoundedDerivedCategory R) n).Linear R where
  map_smul {X Y} f r := by
    apply DerivedCategory.Bounded.ι.map_injective
    have hnat : DerivedCategory.Bounded.ι.map ((shiftFunctor (BoundedDerivedCategory R) n).map (r • f)) ≫
        (DerivedCategory.Bounded.ι.commShiftIso n).hom.app Y =
        (DerivedCategory.Bounded.ι.commShiftIso n).hom.app X ≫
        (shiftFunctor (DerivedCategory (FGModuleCat R)) n).map (DerivedCategory.Bounded.ι.map (r • f)) :=
      (DerivedCategory.Bounded.ι.commShiftIso n).hom.naturality (r • f)
    have hnat' : DerivedCategory.Bounded.ι.map ((shiftFunctor (BoundedDerivedCategory R) n).map f) ≫
        (DerivedCategory.Bounded.ι.commShiftIso n).hom.app Y =
        (DerivedCategory.Bounded.ι.commShiftIso n).hom.app X ≫
        (shiftFunctor (DerivedCategory (FGModuleCat R)) n).map (DerivedCategory.Bounded.ι.map f) :=
      (DerivedCategory.Bounded.ι.commShiftIso n).hom.naturality f
    rw [← cancel_mono ((DerivedCategory.Bounded.ι.commShiftIso n).hom.app Y), hnat,
      Functor.map_smul, Functor.map_smul, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      hnat']

theorem OMA.solution : type_of% @OMA.S_mo_457366.main := by
  intro R _ _ r X hr n
  have : (shiftFunctor (SingularityCategory R) n).Linear R :=
    Shift.linear_of_localization R (perfectComplexes R).trW.Q (perfectComplexes R).trW n
  calc r • 𝟙 ((shiftFunctor (SingularityCategory R) n).obj X)
      = r • (shiftFunctor (SingularityCategory R) n).map (𝟙 X) := by
          rw [CategoryTheory.Functor.map_id]
    _ = (shiftFunctor (SingularityCategory R) n).map (r • 𝟙 X) := by
          rw [CategoryTheory.Functor.map_smul]
    _ = (shiftFunctor (SingularityCategory R) n).map 0 := by
          rw [hr]
    _ = 0 := by
          rw [CategoryTheory.Functor.map_zero]
