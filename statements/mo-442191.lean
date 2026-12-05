import Mathlib

/-! Source: https://mathoverflow.net/questions/442191, Question I for infinite spaces. -/

namespace OMA.S_mo_442191

open Set

/-- The four continuity requirements in Question I. -/
def ContinuousSetOperations (X : Type) [TopologicalSpace X]
    (t : TopologicalSpace (Set X)) : Prop :=
  letI : TopologicalSpace (Set X) := t
  Continuous (fun x : X => ({x} : Set X)) ∧
  Continuous (fun ab : Set X × Set X => ab.1 ∪ ab.2) ∧
  Continuous (fun ab : Set X × Set X => ab.1 ∩ ab.2) ∧
  Continuous (fun ab : Set X × Set X => ab.1 \ ab.2)

/-- Even on an infinite space with indiscrete topology, the powerset can carry
a nonindiscrete topology satisfying all four requirements. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [Infinite X],
    ∃ t : TopologicalSpace (Set X), t ≠ ⊤ ∧ ContinuousSetOperations X t := by sorry

end OMA.S_mo_442191
