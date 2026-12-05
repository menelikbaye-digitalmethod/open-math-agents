import Mathlib

/-!
# A201227: ratio of consecutive terms of the Mordell-curve family with extension sqrt(5)

Source: https://oeis.org/A201227
Credit: @synrize

A201227 (Artur Jasinski, 2011) is defined by

  a(n) = (A201225(n))^3 - (A201226(n))^2,

where A201225 and A201226 are the `x` and `y` values of an infinite family of integral solutions of
the Mordell curve `x^3 - y^2 = d` with quadratic extension `sqrt(5)`.  Its data line starts

  219375, 4566375, 82569375, 1482276375, 26598999375, 477300306375, ...

The entry records the asymptotic statement

  Ratio a(n+1)/a(n) tends to 9 + 4*sqrt(5) when n tends to infinity.

This is the claim formalised here.

Reading of the source (conventions made explicit):
* The entry states the linear recurrence `a(n) = 19*a(n-1) - 19*a(n-2) + a(n-3)` together with the
  initial values `a(1) = 219375`, `a(2) = 4566375`, `a(3) = 82569375`, and its generating function
  `x*(3375*(-65-118*x+7*x^2))/((-1+x)*(1-18*x+x^2))`; this determines the sequence.  The definition
  below is this recurrence, evaluated for `n >= 4`; since the entries of the data line are positive
  and the given recurrence has integer coefficients, the sequence is defined here in `ℤ`, and the
  theorem casts the values to `ℝ`.
* The characteristic polynomial of the recurrence is `(X - 1)*(X^2 - 18*X + 1)`, whose roots are
  `1` and `9 +- 4*sqrt(5)`; `9 + 4*sqrt(5)` is the root of largest absolute value, which is why it
  is the limit of the ratio.  The closed form recorded in the entry is
  `a(n) = 3375*(-11 - (-2+sqrt(5))*(9+4*sqrt(5))^(-n) + (2+sqrt(5))*(9+4*sqrt(5))^n)`.
* The offset of the entry is 1; the definition below sets `a 0 = 0` so that the recurrence can be
  stated for `n >= 1`, and the ratio in `main` starts at `n = 1`, i.e. at `a(2)/a(1)`.  The limit is
  unaffected by the finitely many initial indices.

Data check: the recurrence below gives
`a(1) = 219375`, `a(2) = 4566375`, `a(3) = 82569375`, `a(4) = 1482276375`,
`a(5) = 26598999375`, `a(6) = 477300306375`, matching the data line.  The ratios
`a(n+1)/a(n)` are `20.8154`, `18.0820`, `17.9519`, `17.94470`, `17.944296`, `17.9442723` for
`n = 1, ..., 6`, converging to `9 + 4*sqrt(5) = 17.9442719099...`; the closed form above reproduces
`a(1), ..., a(7)` exactly.
-/

namespace OMA.S_oeis_a201227

/-- A201227: `a(1) = 219375`, `a(2) = 4566375`, `a(3) = 82569375` and
`a(n) = 19*a(n-1) - 19*a(n-2) + a(n-3)` for `n >= 4`, the linear recurrence recorded in the
entry for the sequence `a(n) = A201225(n)^3 - A201226(n)^2`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 219375
  | 2 => 4566375
  | 3 => 82569375
  | n + 4 => 19 * a (n + 3) - 19 * a (n + 2) + a (n + 1)

/-- The statement recorded in A201227: the ratio of consecutive terms tends to `9 + 4*sqrt(5)`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
      Filter.atTop (nhds (9 + 4 * Real.sqrt 5)) := by
  sorry

end OMA.S_oeis_a201227
