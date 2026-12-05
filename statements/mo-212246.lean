import Mathlib

/-!
# A Rademacher moment inequality for 2 < p < 3

Source: https://mathoverflow.net/questions/212246
Credit: @petepp2

For vectors `x₁, …, x_n` in a Euclidean space and independent Rademacher signs `ε_i`, is
`E ‖∑ ε_i x_i‖^p ≤ E |∑ ε_i ‖x_i‖|^p`? Utev proved this for `p ≥ 3`, and `p = 2` is an equality; the
open range is `2 < p < 3`, where the poser expects a positive answer.

Multiplying by `2^n`, the expectations become sums over all sign vectors. We state the positive
answer.
-/

namespace OMA.S_mo_212246

/-- MathOverflow 212246: the inequality holds for `2 < p < 3`. -/
theorem main : ∀ (p : ℝ) (n m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)), 2 < p → p < 3 →
    ∑ ε : Fin n → Bool, ‖∑ i, (if ε i then (1 : ℝ) else -1) • x i‖ ^ p ≤
      ∑ ε : Fin n → Bool, |∑ i, (if ε i then (1 : ℝ) else -1) * ‖x i‖| ^ p := by
  sorry

end OMA.S_mo_212246
