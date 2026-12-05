import Mathlib

/-!
# How similar or different are dense subgroups of a compact group?

Source: https://mathoverflow.net/questions/119910
Credit: @marcusbuffett
-/

namespace OMA.S_mo_119910

open scoped BigOperators

/-- A compact circle group has a countably infinite dense cyclic subgroup
and a countably infinite dense torsion subgroup. In particular the
existence of elements of infinite order is not inherited by other
countably infinite dense subgroups of the same compact group. -/
theorem main :
    ∃ Γ Λ : AddSubgroup (AddCircle (1 : ℝ)),
      Dense (Γ : Set (AddCircle (1 : ℝ))) ∧ Dense (Λ : Set (AddCircle (1 : ℝ))) ∧
        Countable Γ ∧ Infinite Γ ∧ Countable Λ ∧ Infinite Λ ∧
        (∃ a, a ∈ Γ ∧ addOrderOf a = 0 ∧ Γ = AddSubgroup.zmultiples a) ∧
        (∀ a ∈ Λ, IsOfFinAddOrder a) := by
  sorry

end OMA.S_mo_119910
