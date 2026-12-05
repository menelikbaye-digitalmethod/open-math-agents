import Mathlib

/-!
# Two-variable singular perturbation analysis
Source: https://mathoverflow.net/questions/344987

The post considers the quadratic equation

  0 = ε δ x² + ε x + δ (x - 1),   ε ≪ δ ≪ 1,

and asks, for a solution x = O(1), to show that ε x + δ (x - 1) = O(ε δ), or
equivalently x = δ / (ε + δ) + O(ε), and then asks for a derivation that also
gives an explicit expression for the error term up to O(ε²). There is no posted
answer; a comment notes that the first two estimates are immediate from
x² = O(1), and the asker agrees and repeats the request for the next order.

This file states all three with explicit constants. `x = O(1)` is modelled by a
bound `|x| ≤ M`, and every `O(·)` by an inequality whose constant depends only
on `M` and which holds for all ε, δ > 0 (so in particular for ε ≪ δ ≪ 1):

1. For every real root x with |x| ≤ M:
   * |ε x + δ (x - 1)| ≤ M² ε δ,
   * |x - δ / (ε + δ)| ≤ M² ε,
   * |x - (δ / (ε + δ) - ε δ³ / (ε + δ)³)| ≤ M² (M + 1) ε².
   The last line is the explicit error term to order O(ε²): the correction to
   δ / (ε + δ) is -ε δ³ / (ε + δ)³. It comes from iterating the fixed-point
   form x = δ / (ε + δ) - (ε δ / (ε + δ)) x², that is, from expanding in the
   single small parameter ε δ / (ε + δ) ≤ ε with δ / (ε + δ) kept exact, which
   avoids the unknown coefficients x_δ, x_δδ, ... of the two-variable ansatz in
   the post. That description of the method is commentary; the Lean statement
   records the resulting estimates.
2. Such a root exists, so part 1 is not vacuous: for all ε, δ > 0 the equation
   has a root x with 0 < x < 1 (so M = 1 works), and every other real root y
   satisfies y < -(1/ε + 1/δ), so it is not O(1).
-/
namespace OMA.S_mo_344987

theorem main :
    (∀ ε δ M x : ℝ, 0 < ε → 0 < δ → |x| ≤ M →
      ε * δ * x ^ 2 + ε * x + δ * (x - 1) = 0 →
        |ε * x + δ * (x - 1)| ≤ M ^ 2 * (ε * δ) ∧
        |x - δ / (ε + δ)| ≤ M ^ 2 * ε ∧
        |x - (δ / (ε + δ) - ε * δ ^ 3 / (ε + δ) ^ 3)| ≤ M ^ 2 * (M + 1) * ε ^ 2) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ε * δ * x ^ 2 + ε * x + δ * (x - 1) = 0 ∧
        ∀ y : ℝ, ε * δ * y ^ 2 + ε * y + δ * (y - 1) = 0 →
          y = x ∨ y < -(1 / ε + 1 / δ)) := by
  sorry

end OMA.S_mo_344987
