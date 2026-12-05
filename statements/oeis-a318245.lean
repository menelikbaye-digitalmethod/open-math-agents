import Mathlib

/-!
# OEIS A318245: coefficients of a scaled g.f. solving a second-order ODE

Source: https://oeis.org/A318245
Credit: Sudharsan Rajendiran

A318245 is defined by: the scaled g.f. `T(v) = Sum_{n>=0} a(n) (3v/64)^n` satisfies
`9(5v - 4) T + d/dv(16v(v - 1)(3v - 4) T') = 0` and `a(0) = 1`. Comparing coefficients, this is
equivalent to the recurrence given on the OEIS page,
`3n^2 a(n) - 4(28n^2 - 28n + 9) a(n-1) + 64(4n - 5)(4n - 3) a(n-2) = 0` (with `a(-1) = 0`), which
gives `a(1) = 12`. The OEIS page conjectures (tested up to `n = 3*10^6`) that `a(n) mod 3 = 0` for
`n > 0`. We state this: for every `n > 0`, `a(n)` is `3` times an integer.

Conventions: `a` is defined over `ℚ` by the recurrence above, `a(0) = 1`, `a(1) = 12`, and
`a(n+2) = (4(28(n+2)^2 - 28(n+2) + 9) a(n+1) - 64(4(n+2) - 5)(4(n+2) - 3) a(n)) / (3(n+2)^2)`.
-/

namespace OMA.S_oeis_a318245

/-- A318245(n), defined over `ℚ` by its recurrence. -/
def a : ℕ → ℚ
  | 0 => 1
  | 1 => 12
  | n + 2 =>
    (4 * (28 * ((n : ℚ) + 2) ^ 2 - 28 * ((n : ℚ) + 2) + 9) * a (n + 1) -
        64 * (4 * ((n : ℚ) + 2) - 5) * (4 * ((n : ℚ) + 2) - 3) * a n) / (3 * ((n : ℚ) + 2) ^ 2)

theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℤ, a n = 3 * m := by
  sorry

end OMA.S_oeis_a318245
