import Mathlib
/-! # Stratification structure
https://mathoverflow.net/questions/133510

A counterexample in the one-stratum case. The ambient manifold and its sole
stratum are both the entire real line (so the Whitney conditions between
distinct strata are vacuous). We exhibit a smooth action of a finite discrete
Lie group, presenting its orbit space by a quotient map with precisely the
orbit fibers. The proposed single quotient stratum is not even locally
Euclidean without boundary. -/
namespace OMA.S_mo_133510
open Topology
open scoped NNReal

theorem main : ∃ (act : ℤˣ → ℝ → ℝ) (q : ℝ → ℝ≥0),
    (∀ x, act 1 x = x) ∧ (∀ g h x, act (g*h) x = act g (act h x)) ∧
    (∀ g, ContDiff ℝ ⊤ (act g)) ∧ IsQuotientMap q ∧
    (∀ x y, q x = q y ↔ ∃ g, act g x = y) ∧
    (∀ n : ℕ, ¬ Nonempty (ChartedSpace (Fin n → ℝ) ℝ≥0)) := by sorry
end OMA.S_mo_133510
