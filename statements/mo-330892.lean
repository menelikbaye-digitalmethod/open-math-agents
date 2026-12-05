import Mathlib

open TopologicalSpace

namespace OMA.S_mo_330892

/-- MathOverflow 330892, the title question (Question 2 in counterexample form).
Can a Hausdorff Lindelöf space in which all G-delta sets are open have a
point in the closure of a set but in the closure of none of its discrete subsets? -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : LindelofSpace X),
      (∀ s : Set X, IsGδ s → IsOpen s) ∧
      ∃ (A : Set X) (x : X), x ∈ closure A \ A ∧
        ∀ D ⊆ A, IsDiscrete D → x ∉ closure D := by
  sorry

end OMA.S_mo_330892
