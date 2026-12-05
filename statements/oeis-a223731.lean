import Mathlib

/-!
# OEIS A223731: primitive sums of three nonzero squares

Source: https://oeis.org/A223731
Credit: Sudharsan Rajendiran

A223731 lists all positive numbers that are primitive sums of three nonzero squares (offset 1).
The entry gives a conjectured g.f.:
`(x^77 + 2x^76 - 2x^75 + x^74 - x^73 - x^72 + 2x^50 - x^49 + 2x^47 - 2x^46 - x^45 + x^34
+ 2x^33 - 2x^32 + x^31 - x^30 - x^29 + 2x^22 - x^21 + 2x^19 - 2x^18 - x^17 + 3x^15 - 2x^14
+ x^13 - x^12 - x^10 + 2x^9 + 2x^7 + 2x^6 - 3x^4 - 2x^3 - 3x^2 - 3x - 3) x / (-x^6 + x^5 + x - 1)`.
We state it as an identity of formal power series over `ℚ` with the denominator multiplied across.

Conventions: `m` is a primitive sum of three nonzero squares if `m = x^2 + y^2 + z^2` with
positive integers `x, y, z` and `gcd(x, y, z) = 1`. `a n = Nat.nth IsPrimSum3 (n - 1)` is the
`n`-th such number (`Nat.nth` is 0-indexed); because of the factor `x` and offset 1, the series
is `Sum_{n>=1} a(n) x^n`, written `mk fun n => if n = 0 then 0 else a n`.
-/

namespace OMA.S_oeis_a223731

/-- `m` is a primitive sum of three nonzero squares. -/
def IsPrimSum3 (m : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m ∧ Nat.gcd (Nat.gcd x y) z = 1

/-- A223731(n) for `n ≥ 1`: the `n`-th positive primitive sum of three nonzero squares. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsPrimSum3 (n - 1)

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (-X ^ 6 + X ^ 5 + X - 1) =
      X * (X ^ 77 + 2 * X ^ 76 - 2 * X ^ 75 + X ^ 74 - X ^ 73 - X ^ 72 + 2 * X ^ 50 - X ^ 49 +
        2 * X ^ 47 - 2 * X ^ 46 - X ^ 45 + X ^ 34 + 2 * X ^ 33 - 2 * X ^ 32 + X ^ 31 - X ^ 30 -
        X ^ 29 + 2 * X ^ 22 - X ^ 21 + 2 * X ^ 19 - 2 * X ^ 18 - X ^ 17 + 3 * X ^ 15 -
        2 * X ^ 14 + X ^ 13 - X ^ 12 - X ^ 10 + 2 * X ^ 9 + 2 * X ^ 7 + 2 * X ^ 6 - 3 * X ^ 4 -
        2 * X ^ 3 - 3 * X ^ 2 - 3 * X - 3) := by
  sorry

end OMA.S_oeis_a223731
