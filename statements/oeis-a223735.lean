import Mathlib

/-!
# OEIS A223735: Positive numbers that are not a primitive sum of three nonzero squares

Source: https://oeis.org/A223735
Credit: Sudharsan Rajendiran

A223735 (offset 1) lists, in increasing order, the positive numbers that are not representable as
a primitive sum of three nonzero squares, i.e. that have no representation `a^2 + b^2 + c^2` with
`0 < a ≤ b ≤ c` and `gcd(a, b, c) = 1`. Alois P. Heinz conjectured (Apr 06 2013) the g.f.
`x (2x^61 - x^60 + 2x^59 - x^58 - 2x^57 + x^43 + 3x^42 - 3x^41 + x^40 - 2x^39 + 2x^32 - x^31
 + 2x^30 - x^29 - 2x^28 + x^23 + 3x^22 - 3x^21 + x^20 - 2x^19 + x^18 + 2x^16 - 3x^14 + x^12
 + 3x^11 - x^10 + x^6 - x^5 + x^4 + 2x^2 + x + 1) / (x^4 - x^3 - x + 1)`.

Conventions: `a n = Nat.nth P (n - 1)` for `n ≥ 1`, where `P` is the defining property (so
`a 1 = 1`); the g.f. `Sum_{n ≥ 1} a(n) x^n` is `PowerSeries.mk fun n => if n = 0 then 0 else a n`,
and the identity is stated over `ℚ` with the denominator multiplied across.
-/

namespace OMA.S_oeis_a223735

/-- `m` is a positive number that is not a primitive sum of three nonzero squares. -/
def P (m : ℕ) : Prop :=
  0 < m ∧ ¬ ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = m

/-- A223735(n) for `n ≥ 1`: the n-th positive number with property `P`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (X ^ 4 - X ^ 3 - X + 1) =
      X * (2 * X ^ 61 - X ^ 60 + 2 * X ^ 59 - X ^ 58 - 2 * X ^ 57 + X ^ 43 + 3 * X ^ 42
        - 3 * X ^ 41 + X ^ 40 - 2 * X ^ 39 + 2 * X ^ 32 - X ^ 31 + 2 * X ^ 30 - X ^ 29
        - 2 * X ^ 28 + X ^ 23 + 3 * X ^ 22 - 3 * X ^ 21 + X ^ 20 - 2 * X ^ 19 + X ^ 18
        + 2 * X ^ 16 - 3 * X ^ 14 + X ^ 12 + 3 * X ^ 11 - X ^ 10 + X ^ 6 - X ^ 5 + X ^ 4
        + 2 * X ^ 2 + X + 1) := by
  sorry

end OMA.S_oeis_a223735
