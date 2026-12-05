import Mathlib

/-! # Mappings between adaptive networks and Markov processes
Source: https://mathoverflow.net/questions/203259
-/
namespace OMA.S_mo_203259
open Classical

/-- A row of transition probabilities on a finite space. -/
def ProbRow {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- On the full state (topology, vector of vertex labels), the stochastic matrices
are exactly the evolutions obtainable by first updating topology and then updating
labels conditionally on the chosen topology, retaining the old state as input. -/
theorem main : ∀ (N A : Type*) [Fintype N] [Fintype A]
    (K : (SimpleGraph N × (N → A)) → (SimpleGraph N × (N → A)) → ℝ),
    (∀ s, ProbRow (K s)) ↔
    ∃ (T : (SimpleGraph N × (N → A)) → SimpleGraph N → ℝ)
      (L : (SimpleGraph N × (N → A)) → SimpleGraph N → (N → A) → ℝ),
      (∀ s, ProbRow (T s)) ∧ (∀ s g, ProbRow (L s g)) ∧
      ∀ s g a, K s (g,a) = T s g * L s g a := by sorry

end OMA.S_mo_203259
