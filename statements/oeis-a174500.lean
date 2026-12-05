import Mathlib

/-!
# A174500: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A003500(n)) ), where A003500(n) = (2+sqrt(3))^n + (2-sqrt(3))^n.

Source: https://oeis.org/A174500
Credit: @VestigeClub

## The conjecture

OEIS A174500 (offset 1) lists the simple continued fraction
`exp(L) = [1; 2, 1, 12, 1, 50, 1, 192, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*A003500(n))`.
Its FORMULA section states:

> a(2n-1) = 1, a(2n) = A003500(n) - 2, for n>=1 [conjecture].

## Definitions

* `A003500 n` is OEIS A003500, `(2 + sqrt 3)^n + (2 - sqrt 3)^n`, defined as an integer
  sequence by the recurrence `a(0) = 2`, `a(1) = 4`, `a(n+2) = 4 a(n+1) - a(n)`.
  Since `2 ± sqrt 3` are the roots of `t^2 - 4t + 1 = 0`, this recurrence gives the exact
  closed form `(2 + sqrt 3)^n + (2 - sqrt 3)^n` (values `2, 4, 14, 52, 194, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A003500 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 1) of the regular continued fraction
  `GenContFract.of v`: `a(1) = (GenContFract.of v).h` (integer part), and `a(k) = b_(k-2)`
  for `k >= 2` (returning `none` for index `0`).
-/

namespace OMA.S_oeis_a174500

/-- OEIS A003500: `a(n) = (2 + sqrt 3)^n + (2 - sqrt 3)^n`, via `a(n+2) = 4 a(n+1) - a(n)`. -/
def A003500 : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | n + 2 => 4 * A003500 (n + 1) - A003500 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A003500 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A003500 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 1) of the simple continued fraction of `v`:
`a(1)` is the integer part, `a(k)` for `k >= 2` is the `(k-2)`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) (k : ℕ) : Option ℝ :=
  if k = 0 then none
  else if k = 1 then some ((GenContFract.of v).h)
  else (GenContFract.of v).partDens.get? (k - 2)

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (2 * n - 1) = some 1 ∧
    oeisTerm x (2 * n) = some ((A003500 n : ℝ) - 2) := by
  sorry

end OMA.S_oeis_a174500
