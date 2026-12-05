import Mathlib

/-!
# Preserving the lower bound for clipped divisor moments

Source: https://mathoverflow.net/questions/408961
Credit: @harryxo

For a positive-density subset of the positive integers up to `x`, the question
asks whether the lower bound in equation (1) still applies when each divisor
count is replaced by the maximum with the displayed logarithmic threshold.

Formalization notes:
* The divisor count is `n.divisors.card`, with the statement restricted to
  positive integers `n` at most the real bound `x`.
* The range of subsets is expressed by the positive lower density bound
  `c * x ≤ A.card`. The moment exponent `a` and the tolerance `δ` are positive
  real numbers.
* The threshold varies with `n` and is exactly `(Real.log n) ^ (2 * Real.log 2)`.
  The new summand uses the maximum in the source formula.
* Equation (1) is the input bound established in the earlier question. The
  requested conclusion is its transfer to the new sum. This is stated
  pointwise in `x`, so it applies whenever the earlier bound holds, including
  when that bound is only valid for sufficiently large `x`.
-/

open scoped BigOperators

namespace OMA.S_mo_408961

theorem main : ∀ (x c a δ : ℝ) (A : Finset ℕ),
    1 ≤ x → 0 < c → 0 < a → 0 < δ →
    (∀ n ∈ A, 1 ≤ n ∧ (n : ℝ) ≤ x) → c * x ≤ (A.card : ℝ) →
    (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
        ∑ n ∈ A, (n.divisors.card : ℝ) ^ a →
    (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
      ∑ n ∈ A, (max (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2))) ^ a := by
  sorry

end OMA.S_mo_408961
