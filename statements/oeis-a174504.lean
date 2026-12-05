import Mathlib

/-!
# A174504: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A002203(n)) ), where A002203(n) = (1+sqrt(2))^n + (1-sqrt(2))^n.

Source: https://oeis.org/A174504
Credit: @VestigeClub

## The conjecture

OEIS A174504 (offset 0) lists the simple continued fraction
`exp(L) = [1; 1, 5, 1, 13, 33, 1, 81, 197, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*A002203(n))`.
Its FORMULA section states:

> a(3n-3) = 1, a(3n-2) = A002203(2n-1) - 1, a(3n-1) = A002203(2n) - 1, for n>=1 [conjecture].

## Definitions

* `A002203 n` is OEIS A002203 (companion Pell numbers), `(1 + sqrt 2)^n + (1 - sqrt 2)^n`,
  defined as an integer sequence by `a(0) = 2`, `a(1) = 2`, `a(n+2) = 2 a(n+1) + a(n)`.
  Since `1 ± sqrt 2` are the roots of `t^2 - 2t - 1 = 0`, this recurrence gives the exact
  closed form `(1 + sqrt 2)^n + (1 - sqrt 2)^n` (values `2, 2, 6, 14, 34, 82, 198, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A002203 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 0) of the regular continued fraction
  `GenContFract.of v`: `a(0) = (GenContFract.of v).h` (integer part), and `a(k+1) = b_k`
  for `k >= 0`.
-/

namespace OMA.S_oeis_a174504

/-- OEIS A002203: `a(n) = (1 + sqrt 2)^n + (1 - sqrt 2)^n`, via `a(n+2) = 2 a(n+1) + a(n)`. -/
def A002203 : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * A002203 (n + 1) + A002203 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A002203 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A002203 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 0) of the simple continued fraction of `v`:
`a(0)` is the integer part, `a(k+1)` is the `k`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) : ℕ → Option ℝ
  | 0 => some ((GenContFract.of v).h)
  | k + 1 => (GenContFract.of v).partDens.get? k

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 3) = some 1 ∧
    oeisTerm x (3 * n - 2) = some ((A002203 (2 * n - 1) : ℝ) - 1) ∧
    oeisTerm x (3 * n - 1) = some ((A002203 (2 * n) : ℝ) - 1) := by
  sorry

end OMA.S_oeis_a174504
