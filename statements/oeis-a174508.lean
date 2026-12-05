import Mathlib

/-!
# A174508: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A086594(n)) ), where A086594(n) = (4+sqrt(17))^n + (4-sqrt(17))^n.

Source: https://oeis.org/A174508
Credit: @VestigeClub

## The conjecture

OEIS A174508 (offset 0) lists the simple continued fraction
`exp(L) = [1; 7, 65, 1, 535, 4353, 1, 35367, 287297, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*A086594(n))`.
Its FORMULA section states:

> a(3n-3) = 1, a(3n-2) = A086594(2n-1) - 1, a(3n-1) = A086594(2n) - 1, for n>=1 [conjecture].

## Definitions

* `A086594 n` is OEIS A086594, `(4 + sqrt 17)^n + (4 - sqrt 17)^n`,
  defined as an integer sequence by `a(0) = 2`, `a(1) = 8`, `a(n+2) = 8 a(n+1) + a(n)`.
  Since `4 ± sqrt 17` are the roots of `t^2 - 8t - 1 = 0`, this recurrence gives the exact
  closed form `(4 + sqrt 17)^n + (4 - sqrt 17)^n` (values `2, 8, 66, 536, 4354, 35368, 287298, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A086594 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 0) of the regular continued fraction
  `GenContFract.of v`: `a(0) = (GenContFract.of v).h` (integer part), and `a(k+1) = b_k`
  for `k >= 0`.
-/

namespace OMA.S_oeis_a174508

/-- OEIS A086594: `a(n) = (4 + sqrt 17)^n + (4 - sqrt 17)^n`, via `a(n+2) = 8 a(n+1) + a(n)`. -/
def A086594 : ℕ → ℤ
  | 0 => 2
  | 1 => 8
  | n + 2 => 8 * A086594 (n + 1) + A086594 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A086594 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A086594 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 0) of the simple continued fraction of `v`:
`a(0)` is the integer part, `a(k+1)` is the `k`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) : ℕ → Option ℝ
  | 0 => some ((GenContFract.of v).h)
  | k + 1 => (GenContFract.of v).partDens.get? k

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 3) = some 1 ∧
    oeisTerm x (3 * n - 2) = some ((A086594 (2 * n - 1) : ℝ) - 1) ∧
    oeisTerm x (3 * n - 1) = some ((A086594 (2 * n) : ℝ) - 1) := by
  sorry

end OMA.S_oeis_a174508
