import Mathlib

/-!
# OEIS A075127: Safe perfect powers

Source: https://oeis.org/A075127
Credit: Sudharsan Rajendiran

A075127 lists the safe perfect powers: perfect powers `n` such that `(n-1)/2` is also a perfect
power, in increasing order, with offset 1 (`a(1) = 9`, `a(2) = 243`, `a(3) = 289`, ...).
Colin Barker conjectured (Oct 2015) that `a(n) = 35 a(n-1) - 35 a(n-2) + a(n-3)` for `n > 5`, and
that the g.f. is `x(234x^4 - 8182x^3 + 7901x^2 + 72x - 9)/((x-1)(x^2-34x+1))`. We state both, the
g.f. as an identity of formal power series over `ℚ` with the denominator multiplied across; since
the offset is 1, the series is `Σ_{n ≥ 1} a(n) x^n` (coefficient `0` at `x^0`).

Conventions: a perfect power is a natural number `m^k` with `m ≥ 1` and `k ≥ 2` (so `1` is a perfect
power and `0` is not, as in A001597). `(n-1)/2` being a perfect power is read as: `n` is odd and
`(n-1)/2` is a perfect power. `a(n)` is `Nat.nth` (0-indexed) of the set of such `n`, at `n - 1`.
-/

namespace OMA.S_oeis_a075127

/-- `n` is a perfect power: `n = m^k` for some `m ≥ 1` and `k ≥ 2`. -/
def IsPerfectPower (n : ℕ) : Prop := ∃ m k : ℕ, 1 ≤ m ∧ 2 ≤ k ∧ m ^ k = n

/-- `n` is a safe perfect power: `n` is a perfect power, `n` is odd, and `(n-1)/2` is a perfect
power. -/
def IsSafePerfectPower (n : ℕ) : Prop :=
  IsPerfectPower n ∧ Odd n ∧ IsPerfectPower ((n - 1) / 2)

/-- A075127(n) for `n ≥ 1`: the `n`-th safe perfect power in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsSafePerfectPower (n - 1)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 35 * a (n - 1) - 35 * a (n - 2) + a (n - 3)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) * (X ^ 2 - 34 * X + 1)) =
      X * (234 * X ^ 4 - 8182 * X ^ 3 + 7901 * X ^ 2 + 72 * X - 9) := by
  sorry

end OMA.S_oeis_a075127
