import Mathlib
/-! # A linear-size representation of a quadratic interaction
The n² pairwise products of the rank-one quadratic function sum to the square
of a single sum. Thus this nonseparable continuous family has a representation
using addition and one univariate square with O(n) operations, a special case
of the computational-complexity question.
Source: https://mathoverflow.net/questions/284164
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_284164
theorem main : ∀ (n : ℕ) (x : Fin n → ℝ),
  (∑ i, ∑ j, x i*x j) = (∑ i, x i)^2 := by sorry
end OMA.S_mo_284164