import Mathlib

/-!
# Monotonicity is preserved by the recursion f_{n+1}(x) = (f_n(x^2) + f_n((1-x)^2))/2

Source: https://mathoverflow.net/questions/74175
Credit: @max-otc

Claim: with f_0(x) = x(1-x) and f_{n+1}(x) = (f_n(x^2) + f_n((1-x)^2))/2, every f_n is
increasing on [0, 1/2] and decreasing on [1/2, 1].
Conventions: f_n is a function ℝ → ℝ, n starts at 0. Increasing and decreasing are read in the
weak sense (MonotoneOn and AntitoneOn).
-/

namespace OMA.S_mo_74175

/-- The recursively defined sequence of functions f_n. -/
noncomputable def f : ℕ → ℝ → ℝ
  | 0 => fun x => x * (1 - x)
  | n + 1 => fun x => (f n (x ^ 2) + f n ((1 - x) ^ 2)) / 2

theorem main : ∀ n : ℕ, MonotoneOn (f n) (Set.Icc (0 : ℝ) (1 / 2)) ∧
    AntitoneOn (f n) (Set.Icc (1 / 2 : ℝ) 1) := by
  sorry

end OMA.S_mo_74175
