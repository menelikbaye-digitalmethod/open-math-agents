import Mathlib

/-!
# OEIS A284672: exponents of powers of 7 that contain all ten decimal digits

Source: https://oeis.org/A284672
Credit: Sudharsan Rajendiran

A284672 lists, in increasing order, the exponents `k` such that the decimal expansion of `7^k`
contains all ten digits `0, ..., 9` (offset 1, so `a(1) = 18`). It is conjectured in the OEIS entry
that `a(n) = n + 34` for `n > 27`, with the corresponding g.f.
`x(-x^28 + x^27 - x^7 + x^6 - x^4 - 5x^3 - 2x^2 - 9x + 18)/(x - 1)^2`. We state both: the closed
form for `n > 27`, and the g.f. as an identity of formal power series over `ℤ` with the denominator
multiplied across, the series being `Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: `7^k` is pandigital when every `d < 10` occurs in `Nat.digits 10 (7 ^ k)`; `a n` is the
`n`-th such `k` counting from `n = 1`, i.e. `Nat.nth P (n - 1)`.
-/

namespace OMA.S_oeis_a284672

/-- `7^k` contains all ten decimal digits. -/
def Pan (k : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 (7 ^ k)

/-- A284672(n) for `n ≥ 1`: the `n`-th exponent `k` (in increasing order) with `7^k` pandigital. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Pan (n - 1)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 27 < n → a n = n + 34) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (X - 1) ^ 2 =
      X * (-X ^ 28 + X ^ 27 - X ^ 7 + X ^ 6 - X ^ 4 - 5 * X ^ 3 - 2 * X ^ 2 - 9 * X + 18) := by
  sorry

end OMA.S_oeis_a284672
