import Mathlib

open scoped commutatorElement

namespace OMA.S_mo_435656

open scoped commutatorElement

/-- Source: https://mathoverflow.net/questions/435656
If a group has only one commutator value, its derived subgroup is trivial.
Consequently, the strict bound displayed in the question needs an endpoint
qualification at n = 1: both sides there evaluate to 1. The general question
about improved bounds for larger n is not addressed. -/
theorem main :
    (∀ (G : Type) [Group G], (∃ c : G, ∀ a b : G, ⁅a, b⁆ = c) →
      commutator G = ⊥) ∧
    ¬ ((1 : ℝ) < (1 : ℝ) ^ (2 * 1^2 * (Real.log 1 / Real.log 2))) := by
  sorry

open scoped commutatorElement

end OMA.S_mo_435656