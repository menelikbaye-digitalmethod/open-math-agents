import Mathlib
/-! # Positive increments and total variation
For any finite sequence of real observations, twice the sum of positive
increments equals the total absolute increment plus the net displacement.
This gives a precise discrete form of the positive-innovation quantity in the
question; convergence of such sums requires additional assumptions.
Source: https://mathoverflow.net/questions/254138
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_254138
theorem main : ∀ (x : ℕ → ℝ) (n : ℕ),
  2*(∑ i ∈ Finset.range n, max (x (i+1)-x i) 0) =
    (∑ i ∈ Finset.range n, |x (i+1)-x i|) + x n-x 0 := by sorry
end OMA.S_mo_254138