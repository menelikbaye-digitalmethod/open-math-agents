import Mathlib

/-!
# Differentiating a smooth cutoff in its moving endpoint

In MathOverflow 441273, tomos asks about replacing a sharp cutoff in an
exponential sum by smooth weights. In the proposed partial summation argument,
the derivative of the weight with respect to its endpoint v is expected to
be uniformly of order 1/v.
https://mathoverflow.net/questions/441273

The statement tests that derivative estimate under the original cutoff and
uniform derivative bounds in the spatial variable t. The endpoint variable
is also assumed smooth so that this derivative exists everywhere.
-/

namespace OMA.S_mo_441273

open scoped ContDiff

def Cutoff (Y : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ v, ContDiff ℝ ∞ (w v)) ∧
  (∀ t, ContDiff ℝ ∞ (fun v => w v t)) ∧
  (∀ v t, 1 < t → t < v → w v t = 1) ∧
  (∀ v t, v + Y < t → w v t = 0) ∧
  (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v t, ‖iteratedDeriv n (w v) t‖ ≤ C / Y ^ n)

theorem main : ∀ (Y : ℝ), 0 < Y → ∀ w : ℝ → ℝ → ℝ, Cutoff Y w →
    ∃ C : ℝ, 0 < C ∧ ∀ v t : ℝ, 1 < v → ‖deriv (fun x => w x t) v‖ ≤ C / v := by
  sorry

end OMA.S_mo_441273
