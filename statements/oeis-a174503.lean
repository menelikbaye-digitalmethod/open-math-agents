import Mathlib

/-!
# A174503: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A087799(n)) ), where A087799(n) = (5+sqrt(24))^n + (5-sqrt(24))^n.

Source: https://oeis.org/A174503
Credit: @VestigeClub

## The conjecture

OEIS A174503 (offset 0) lists the simple continued fraction
`exp(L) = [1; 8, 1, 96, 1, 968, 1, 9600, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*A087799(n))`.
Its FORMULA section states:

> a(2n-2) = 1, a(2n-1) = A087799(n) - 2, for n>=1 [conjecture].

## Definitions

* `A087799 n` is OEIS A087799, `(5 + sqrt 24)^n + (5 - sqrt 24)^n`, defined as an integer
  sequence by the recurrence `a(0) = 2`, `a(1) = 10`, `a(n+2) = 10 a(n+1) - a(n)`.
  Since `5 ± sqrt 24` are the roots of `t^2 - 10t + 1 = 0`, this recurrence gives the exact
  closed form `(5 + sqrt 24)^n + (5 - sqrt 24)^n` (values `2, 10, 98, 970, 9602, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A087799 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 0) of the regular continued fraction
  `GenContFract.of v`: `a(0) = (GenContFract.of v).h` (integer part), and `a(k+1) = b_k`
  for `k >= 0`.
-/

namespace OMA.S_oeis_a174503

/-- OEIS A087799: `a(n) = (5 + sqrt 24)^n + (5 - sqrt 24)^n`, via `a(n+2) = 10 a(n+1) - a(n)`. -/
def A087799 : ℕ → ℤ
  | 0 => 2
  | 1 => 10
  | n + 2 => 10 * A087799 (n + 1) - A087799 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A087799 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A087799 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 0) of the simple continued fraction of `v`:
`a(0)` is the integer part, `a(k+1)` is the `k`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) : ℕ → Option ℝ
  | 0 => some ((GenContFract.of v).h)
  | k + 1 => (GenContFract.of v).partDens.get? k

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (2 * n - 2) = some 1 ∧
    oeisTerm x (2 * n - 1) = some ((A087799 n : ℝ) - 2) := by
  sorry

end OMA.S_oeis_a174503
