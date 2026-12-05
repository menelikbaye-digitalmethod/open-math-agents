import Mathlib

/-!
# An irregular simply connected covering space

Source: https://mathoverflow.net/questions/496618

The base is path connected and the covering space is simply connected. Irregularity
means that two points in a common fiber cannot be carried to each other by any
homeomorphism of the covering space commuting with the projection. Choosing one
of these two points and its image provides the basepoints of the source question.
-/

namespace OMA.S_mo_496618

/-- Some fiber of the covering has two points in different deck orbits. -/
def IsIrregular {X Y : Type*} [TopologicalSpace Y] (p : Y → X) : Prop :=
  ∃ y z : Y, p y = p z ∧
    ¬ ∃ d : Y ≃ₜ Y, (∀ t : Y, p (d t) = p t) ∧ d y = z

theorem main :
    ∃ (X Y : Type) (topX : TopologicalSpace X) (topY : TopologicalSpace Y),
      letI := topX
      letI := topY
      PathConnectedSpace X ∧ SimplyConnectedSpace Y ∧
        ∃ p : Y → X, Function.Surjective p ∧ IsCoveringMap p ∧ IsIrregular p := by
  sorry

end OMA.S_mo_496618
