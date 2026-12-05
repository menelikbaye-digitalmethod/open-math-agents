import Mathlib

/-!
# Pro-discrete modules vs modules over the completed ring

Source: https://mathoverflow.net/questions/289167
Credit: @marcusbuffett
-/

namespace OMA.S_mo_289167

open scoped BigOperators

universe u

open CategoryTheory

/-- The proposed equivalence between algebraic modules over the completion
and topological modules over the completion fails even for nontrivial
discrete rings, which are already complete. -/
theorem main :
    ∀ (R : Type u) [Ring R] [Nontrivial R] [TopologicalSpace R] [DiscreteTopology R],
      ¬ Nonempty (TopModuleCat.{u} R ≌ ModuleCat.{u} R) := by sorry

end OMA.S_mo_289167
