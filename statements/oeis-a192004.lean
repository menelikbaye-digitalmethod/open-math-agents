import Mathlib

/-!
# OEIS A192004: Minimal polynomial of `2 * cos(π / n)` evaluated at `-1`

Source: https://oeis.org/A192004

`a(n)` (offset 1) is the minimal monic polynomial `C(n, x)` over `ℚ` of `2 * cos(π / n)`,
evaluated at `x = -1`.

Conjecture (Antti Karttunen, May 27 2017): for all `n ≥ 1`, `a(n) = -1` when `n = 2 ^ k`
with `k ≥ 1`, `a(n) = -2` when `n = 3 * 2 ^ k` with `k ≥ 0`, and `a(n) = 1` otherwise
(in particular `a(1) = 1`).
-/

namespace OMA.S_oeis_a192004

open Classical in
/-- The minimal polynomial over `ℚ` of `2 * cos(π / n)` evaluated at `-1`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (minpoly ℚ ((2 : ℝ) * Real.cos (Real.pi / (n : ℝ)))).eval (-1)

open Classical in
/-- Karttunen's characterization of `A192004(n)` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = if (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k) then -1
          else if (∃ k : ℕ, n = 3 * 2 ^ k) then -2
          else 1 := by
  sorry

end OMA.S_oeis_a192004
