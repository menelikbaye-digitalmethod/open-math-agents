import Mathlib

/-!
# A strictly increasing analytic function through the key points of the iterated logarithm

Source: https://mathoverflow.net/questions/462540

The question (MathOverflow 462540) asks whether there is a function f that is strictly
increasing (at least for x > 0), real analytic, and goes through all points where the base-2
iterated logarithm increments its value: f(1) = 0, f(2) = 1, f(4) = 2, f(16) = 3,
f(2^16) = 4, and so on.

What is stated: the positive answer, in a strong form: there is a function f : ℝ → ℝ that is
real analytic on all of ℝ, strictly increasing on all of ℝ, and satisfies f(tower n) = n for
every natural number n, where tower 0 = 1 and tower (n+1) = 2 ^ (tower n).
-/

namespace OMA.S_mo_462540

/-- The power tower of twos: 1, 2, 4, 16, 65536, ... -/
def tower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ tower n

theorem main : ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ StrictMono f ∧
    ∀ n : ℕ, f (tower n : ℝ) = n := by
  sorry

end OMA.S_mo_462540
