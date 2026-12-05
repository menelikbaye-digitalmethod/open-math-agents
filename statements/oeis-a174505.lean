import Mathlib

/-!
# A174505: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*Lucas(n)) ), where Lucas(n) = A000032(n) = ((1+sqrt(5))/2)^n + ((1-sqrt(5))/2)^n.

Source: https://oeis.org/A174505
Credit: @VestigeClub

## The conjecture

OEIS A174505 (offset 0) lists the simple continued fraction
`exp(L) = [3; 1, 3, 6, 1, 10, 17, 1, 28, 46, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*Lucas(n))`.
Its FORMULA section states:

> a(3n-2) = 1, a(3n-1) = A000032(2n+1) - 1, a(3n) = A000032(2n+2) - 1, for n>=1 [conjecture].

## Definitions

* `A000032 n` is OEIS A000032 (Lucas numbers), `((1 + sqrt 5)/2)^n + ((1 - sqrt 5)/2)^n`,
  defined as an integer sequence by `a(0) = 2`, `a(1) = 1`, `a(n+2) = a(n+1) + a(n)`.
  Since `(1 ± sqrt 5)/2` are the roots of `t^2 - t - 1 = 0`, this recurrence gives the exact
  closed form `((1 + sqrt 5)/2)^n + ((1 - sqrt 5)/2)^n` (values `2, 1, 3, 4, 7, 11, 18, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A000032 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 0) of the regular continued fraction
  `GenContFract.of v`: `a(0) = (GenContFract.of v).h` (integer part), and `a(k+1) = b_k`
  for `k >= 0`.
-/

namespace OMA.S_oeis_a174505

/-- OEIS A000032 (Lucas numbers): `a(n) = ((1 + sqrt 5)/2)^n + ((1 - sqrt 5)/2)^n`. -/
def A000032 : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => A000032 (n + 1) + A000032 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A000032 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A000032 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 0) of the simple continued fraction of `v`:
`a(0)` is the integer part, `a(k+1)` is the `k`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) : ℕ → Option ℝ
  | 0 => some ((GenContFract.of v).h)
  | k + 1 => (GenContFract.of v).partDens.get? k

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 2) = some 1 ∧
    oeisTerm x (3 * n - 1) = some ((A000032 (2 * n + 1) : ℝ) - 1) ∧
    oeisTerm x (3 * n) = some ((A000032 (2 * n + 2) : ℝ) - 1) := by
  sorry

end OMA.S_oeis_a174505
