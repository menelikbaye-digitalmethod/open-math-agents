import Mathlib

/-! A fully faithful subfunctor of a covariant representable can fail to preserve
limits, already for the empty diagram.

Source: https://mathoverflow.net/questions/363806
-/

namespace OMA.S_mo_363806

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (A : Discrete PUnit) (F : Discrete PUnit ⥤ Type)
      (ι : F ⟶ coyoneda.obj (Opposite.op A)),
      (∀ X, Function.Injective (ι.app X)) ∧
      Nonempty F.FullyFaithful ∧ ¬ PreservesLimits F := by sorry

end OMA.S_mo_363806
