import Mathlib

/-!
# A174507: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A085447(n)) ), where A085447(n) = (3+sqrt(10))^n + (3-sqrt(10))^n.

Source: https://oeis.org/A174507
Credit: @VestigeClub

## The conjecture

OEIS A174507 (offset 0) lists the simple continued fraction
`exp(L) = [1; 5, 37, 1, 233, 1441, 1, 8885, 54757, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*A085447(n))`.
Its FORMULA section states:

> a(3n-3) = 1, a(3n-2) = A085447(2n-1) - 1, a(3n-1) = A085447(2n) - 1, for n>=1 [conjecture].

## Definitions

* `A085447 n` is OEIS A085447, `(3 + sqrt 10)^n + (3 - sqrt 10)^n`,
  defined as an integer sequence by `a(0) = 2`, `a(1) = 6`, `a(n+2) = 6 a(n+1) + a(n)`.
  Since `3 ± sqrt 10` are the roots of `t^2 - 6t - 1 = 0`, this recurrence gives the exact
  closed form `(3 + sqrt 10)^n + (3 - sqrt 10)^n` (values `2, 6, 38, 234, 1442, 8886, 54758, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A085447 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 0) of the regular continued fraction
  `GenContFract.of v`: `a(0) = (GenContFract.of v).h` (integer part), and `a(k+1) = b_k`
  for `k >= 0`.
-/

namespace OMA.S_oeis_a174507

/-- OEIS A085447: `a(n) = (3 + sqrt 10)^n + (3 - sqrt 10)^n`, via `a(n+2) = 6 a(n+1) + a(n)`. -/
def A085447 : ℕ → ℤ
  | 0 => 2
  | 1 => 6
  | n + 2 => 6 * A085447 (n + 1) + A085447 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A085447 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A085447 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 0) of the simple continued fraction of `v`:
`a(0)` is the integer part, `a(k+1)` is the `k`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) : ℕ → Option ℝ
  | 0 => some ((GenContFract.of v).h)
  | k + 1 => (GenContFract.of v).partDens.get? k

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 3) = some 1 ∧
    oeisTerm x (3 * n - 2) = some ((A085447 (2 * n - 1) : ℝ) - 1) ∧
    oeisTerm x (3 * n - 1) = some ((A085447 (2 * n) : ℝ) - 1) := by
  sorry

end OMA.S_oeis_a174507
