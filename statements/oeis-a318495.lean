import Mathlib

/-!
# OEIS A318495: coefficients of a scaled g.f. solving a second-order ODE

Source: https://oeis.org/A318495
Credit: Sudharsan Rajendiran

A318495 is defined by: the scaled g.f. `T(u) = Sum_{n>=0} a(n) (u/16)^n` satisfies
`5(21u - 16) T + d/du(4u(u - 1)(27u - 32) T') = 0` and `a(0) = 1`. Comparing coefficients, this is
equivalent to the recurrence given on the OEIS page,
`2n^2 a(n) - (59n^2 - 59n + 20) a(n-1) + 12(6n - 7)(6n - 5) a(n-2) = 0` (with `a(-1) = 0`), which
gives `a(1) = 10`. The OEIS page conjectures (tested up to `n = 10^6`) that `a(n) mod 10 = 0` for
`n > 0`. We state this: for every `n > 0`, `a(n)` is `10` times an integer.

Conventions: `a` is defined over `ℚ` by the recurrence above, `a(0) = 1`, `a(1) = 10`, and
`a(n+2) = ((59(n+2)^2 - 59(n+2) + 20) a(n+1) - 12(6(n+2) - 7)(6(n+2) - 5) a(n)) / (2(n+2)^2)`.
-/

namespace OMA.S_oeis_a318495

/-- A318495(n), defined over `ℚ` by its recurrence. -/
def a : ℕ → ℚ
  | 0 => 1
  | 1 => 10
  | n + 2 =>
    ((59 * ((n : ℚ) + 2) ^ 2 - 59 * ((n : ℚ) + 2) + 20) * a (n + 1) -
        12 * (6 * ((n : ℚ) + 2) - 7) * (6 * ((n : ℚ) + 2) - 5) * a n) / (2 * ((n : ℚ) + 2) ^ 2)

theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℤ, a n = 10 * m := by
  sorry

end OMA.S_oeis_a318495
