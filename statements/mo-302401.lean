import Mathlib

/-!
# Bluffing indifference in half-street no-limit poker

Source: https://mathoverflow.net/questions/302401

The question asks why the cutoff `x(s) = x(0)/(1+s)` is compatible with
indifference among positive bluff sizes even though weaker hands prefer
bluffing to checking.

Formalization notes:
* Hands have uniform ranks on the unit interval, with smaller ranks stronger.
  If Y checks with rank `y`, the probability of winning the unit pot is `1-y`.
* When X calls with ranks up to `c`, a bet of size `s` wins the pot on a fold,
  wins the pot plus the matching bet on a winning call, and loses the bet on a
  losing call. Their probabilities are `1-c`, `max 0 (c-y)`, and `min c y`.
  Ties have probability zero.
* The threshold `x 0` is the reference calling cutoff at zero. The condition
  `x s ≤ x 0` for positive sizes records that X never calls with a weaker hand.
* The first clause characterizes the schedule by indifference to checking at
  the cutoff. The second gives the gain over checking for each weak hand.
  A disproof would give valid thresholds violating one of these clauses.
-/

namespace OMA.S_mo_302401

noncomputable def checkValue (y : ℝ) : ℝ := 1 - y

noncomputable def betValue (s c y : ℝ) : ℝ :=
  (1 - c) + (1 + s) * max 0 (c - y) - s * min c y

theorem main : ∀ x : ℝ → ℝ, x 0 ∈ Set.Icc 0 1 →
    (∀ s > 0, x s ∈ Set.Icc 0 (x 0)) →
    ((∀ s > 0, betValue s (x s) (x 0) = checkValue (x 0)) ↔
      ∀ s > 0, x s = x 0 / (1 + s)) ∧
    ((∀ s > 0, x s = x 0 / (1 + s)) →
      ∀ y ∈ Set.Icc (x 0) 1, ∀ s > 0,
        betValue s (x s) y - checkValue y = y - x 0) := by
  sorry

end OMA.S_mo_302401
