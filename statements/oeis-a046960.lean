import Mathlib

/-!
# A046960: Bessel function J_0(n) is a monotonically decreasing positive sequence

Source: https://oeis.org/A046960
Credit: @Andyi955

OEIS A046960 (offset 0) is the greedy sequence of positive integers `a(0) = 1, a(1) = 2, a(2) = 6,
a(3) = 12, ...` along which the Bessel function of the first kind of order zero, `J_0(x)`, forms a
strictly decreasing sequence of positive numbers: `a(0) = 1`, and for each `n`, `a(n + 1)` is the
smallest integer `m > a(n)` such that `0 < J_0(m) < J_0(a(n))`.

Chai Wah Wu (Mar 05 2021) conjectured that `a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 10`
(equivalently, given the initial terms `a(0)..a(10) = 1, 2, 6, 12, 21, 37, 40, 84, 128, 172, 882`,
that the generating function is
`(666*x^10 + 41*x^7 - 13*x^6 + 7*x^5 + 3*x^4 + 2*x^3 + 3*x^2 + 1) / (x - 1)^2`).

## Encoding

* `besselJ0 x` is defined by the standard globally convergent power series
  `J_0(x) = ∑' k : ℕ, (-1)^k * (x / 2)^(2 * k) / (k!)^2`.
* `a046960` is defined recursively with `a046960 0 = 1` and `a046960 (n + 1)` as the `sInf` in `ℕ`
  of `{m : ℕ | a046960 n < m ∧ 0 < besselJ0 m ∧ besselJ0 m < besselJ0 (a046960 n)}`.
* The recurrence `a(n) = 2 * a(n - 1) - a(n - 2)` for `n > 10` is written without `ℕ`-subtraction
  truncation as `a046960 n + a046960 (n - 2) = 2 * a046960 (n - 1)`.
-/

namespace OMA.S_oeis_a046960

/-- The Bessel function of the first kind of order zero,
`J_0(x) = ∑_{k=0}^∞ (-1)^k (x / 2)^(2k) / (k!)^2`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

/-- OEIS A046960 (offset 0): `a(0) = 1`, and `a(n + 1)` is the smallest integer `m > a(n)` such
that `0 < J_0(m) < J_0(a(n))`. -/
noncomputable def a046960 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      sInf {m : ℕ | a046960 n < m ∧ 0 < besselJ0 m ∧ besselJ0 m < besselJ0 (a046960 n)}

/-- Conjecture of Chai Wah Wu (Mar 05 2021) for OEIS A046960:
`a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 10`. -/
theorem main : ∀ n > 10, a046960 n + a046960 (n - 2) = 2 * a046960 (n - 1) := by
  sorry

end OMA.S_oeis_a046960
