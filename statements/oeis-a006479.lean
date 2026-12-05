import Mathlib

/-!
# A006479: From variance of Fibonacci search.

Source: https://oeis.org/A006479

Conjecture (R. J. Mathar, equivalent to Plouffe g.f.):
a(n) = -3 - 2*A001629(n+2) - 3*A001629(n+1) + 2*A001628(n-1) + A020701(n+1).

Conventions: offset 0; `a` is given by the Plouffe g.f.
x^3(1+x+x^2)/((1-x)(1-x-x^2)^3) as a linear recurrence; A001628(-1) = 0.
-/

namespace OMA.S_oeis_a006479

/-- Coefficients of the Plouffe g.f. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 5
  | 5 => 18
  | 6 => 52
  | n + 7 => 4 * a (n + 6) - 3 * a (n + 5) - 5 * a (n + 4) + 5 * a (n + 3)
      + 3 * a (n + 2) - 2 * a (n + 1) - a n

/-- A001629: self-convolution of the Fibonacci numbers. -/
def u : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => u (n + 1) + u n + Nat.fib (n + 1)

/-- `v n` is A001628(n-1), with `v 0 = 0`. -/
def v : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => v (n + 1) + v n + u (n + 3)

/-- Mathar's formula; A020701(n+1) is `fib (n+5)`. -/
theorem main : ∀ n : ℕ, a n = -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ)
    + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ) := by
  sorry

end OMA.S_oeis_a006479
