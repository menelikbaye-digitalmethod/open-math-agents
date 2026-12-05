import Mathlib

/-!
# Locally constant constructible vs locally constant

Source: https://mathoverflow.net/questions/158484
Credit: @marcusbuffett
-/

namespace OMA.S_mo_158484

open scoped BigOperators

open CategoryTheory Opposite

/-- Sheaves of sets on a geometric point, presented by the terminal site. -/
abbrev PointSite := Discrete Unit

abbrev pointTopology : GrothendieckTopology PointSite := ⊥

abbrev pointObject : PointSite := Discrete.mk ()

noncomputable abbrev pointFiber : Sheaf pointTopology (Type) ⥤ Type :=
  (GrothendieckTopology.pointBot pointObject).sheafFiber

/-- On a geometric point, constructibility of a set-valued sheaf means that
its single geometric stalk is finite. A constant sheaf can fail this test. -/
theorem main :
    ∃ F : Sheaf pointTopology (Type),
      F.IsConstant pointTopology ∧ ¬ Finite (pointFiber.obj F) := by sorry

end OMA.S_mo_158484
