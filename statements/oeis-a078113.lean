import Mathlib

/-!
# A078113: Let u(1)=u(2)=1, u(3)=n, u(k) = (1/2)*abs(2*u(k-1) -u(k-2)-u(k-3)); sequence gives values of n such that Sum_{k>=1} u(k) is an integer.

Source: https://oeis.org/A078113
Credit: @ivillar

Status: false as stated (counterexample: the coefficient of x^1 of the g.f. identity; the g.f.
gives a(1) = -2, but a(1) = 2), kept as the target of a disproof.

Conjecture (Colin Barker, Aug 14 2013), in the formula section of A078113:
a(n) = -3+2^(1/2*(-5+n))*(10-10*(-1)^n+9*sqrt(2)+9*(-1)^n*sqrt(2)).
a(n) = a(n-1)+2*a(n-2)-2*a(n-3).
G.f.: x*(3*x^2-4*x-2) / ((x-1)*(2*x^2-1)).
(The separate conjecture of Bill McEachen, Jun 21 2025, a(n) = 2*a(n-2) + 3 for odd n > 2, is
not part of this statement.)

Offset 1; data 2, 6, 7, 15, 17, 33, 37, 69, 77, 141, 157, ...

Formalization notes:
* For a positive integer m (the n of the name), `u m k` is u(k) for k ≥ 1, with u(3) = m, as a
  rational number (`u m 0` is an unused placeholder). m qualifies when the series
  Sum_{k>=1} u(k) converges, in `ℝ`, to an integer (`HasSum`, so convergence is part of the
  condition). a(n) is the n-th qualifying m in increasing order, `Nat.nth` with index n - 1.
  A numerical evaluation of this definition (exact partial sums of 400 terms) gives the 11
  terms 2, 6, 7, ..., 157 below 200, as in the data.
* Barker's three formulas are stated as one conjunction: the closed form in `ℝ` for every
  n ≥ 1 (real power `2^((n-5)/2)`), the recurrence in `ℤ` for every n ≥ 4 (no range is given;
  this is the range where all indices are ≥ 1), and the g.f. Sum_{n>=1} a(n) x^n as an identity
  of formal power series over `ℚ` with the denominator cleared (the coefficient of x^0 is 0).
* As printed, the g.f. gives the negatives of the terms (-2, -6, -7, ...): its denominator
  (x-1)*(2*x^2-1) has constant coefficient 1, and its numerator x*(3*x^2-4*x-2) has coefficient
  -2 at x^1. The closed form and the recurrence agree with the data.
-/

namespace OMA.S_oeis_a078113

open PowerSeries

/-- `u m k` = u(k) for k ≥ 1, where u(1) = u(2) = 1, u(3) = m and
u(k) = |2 u(k-1) - u(k-2) - u(k-3)| / 2 for k ≥ 4 (`u m 0` is a placeholder). -/
def u (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => m
  | k + 4 => |2 * u m (k + 3) - u m (k + 2) - u m (k + 1)| / 2

/-- m is a term: m ≥ 1 and Sum_{k>=1} u(k) converges to an integer. -/
def IsTerm (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ z : ℤ, HasSum (fun k : ℕ => (u m (k + 1) : ℝ)) (z : ℝ)

/-- A078113(n), n ≥ 1: the n-th term. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- Barker's conjectures: closed form, recurrence and g.f. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) = -3 + (2 : ℝ) ^ (((n : ℝ) - 5) / 2) *
      (10 - 10 * (-1) ^ n + 9 * Real.sqrt 2 + 9 * (-1) ^ n * Real.sqrt 2)) ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3)) ∧
    mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((X - 1) * (2 * X ^ 2 - 1)) =
      X * (3 * X ^ 2 - 4 * X - 2) := by
  sorry

end OMA.S_oeis_a078113
