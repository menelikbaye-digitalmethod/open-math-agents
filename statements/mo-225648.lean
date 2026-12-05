import Mathlib

/-!
# Eventwise bounds do not guarantee a solution to a stochastic kernel equation

Source: https://mathoverflow.net/questions/225648

The proposed test considers each measurable event separately. A finite discrete pair
of Polish spaces already gives a counterexample: take two input states and three output
states. Probability measures are given by their atom masses. Eventwise bounds hold,
but the desired output law is outside the line segment of the two kernel laws.
-/

namespace OMA.S_mo_225648

open scoped BigOperators

def ProbabilityMass {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

theorem main :
    ∃ (k : Fin 2 → Fin 3 → ℝ) (ν : Fin 3 → ℝ),
      (∀ x, ProbabilityMass (k x)) ∧ ProbabilityMass ν ∧
      (∀ E : Finset (Fin 3),
        (∃ x, (∑ j ∈ E, k x j) ≤ ∑ j ∈ E, ν j) ∧
        (∃ x, (∑ j ∈ E, ν j) ≤ ∑ j ∈ E, k x j)) ∧
      ¬ ∃ μ : Fin 2 → ℝ, ProbabilityMass μ ∧
        ∀ j, ν j = ∑ x, μ x * k x j := by
  sorry

end OMA.S_mo_225648
