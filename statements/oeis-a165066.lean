import Mathlib

/-!
# OEIS A165066: number of n-digit fixed points under the base-6 Kaprekar map

Source: https://oeis.org/A165066
Credit: Sudharsan Rajendiran

A165066(n) is the number of n-digit fixed points under the base-6 Kaprekar map A165051 (offset 1). The
base-6 Kaprekar map sends `x` to (the number whose base-6 digits are those of `x` sorted into
descending order) minus (the number whose base-6 digits are those of `x` sorted into ascending
order). Chai Wah Wu conjectured (Apr 2024) the recurrence
`a(n) = -a(n-1) + a(n-3) + 2a(n-4) + 2a(n-5) + a(n-6) - a(n-7) - 2a(n-8) - 2a(n-9) - a(n-10) + a(n-12) + a(n-13)` for `n > 15` and the g.f.
`x(-x^14 + x^8 - x^5 + x^4 - x^2 - x - 1)/((x - 1)^3 (x + 1)^2 (x^2 + 1)(x^2 + x + 1)(x^4 + x^3 + x^2 + x + 1))`.
We state both: the recurrence over `ℤ` for `n > 15`, and the g.f. as an identity of formal power
series over `ℤ` with the denominator multiplied across, the series being `Sum_{n>=1} a(n) x^n`
(coefficient `0` at `n = 0`, matching the factor `x`).

Conventions: digits are taken with `Nat.digits 6` (no leading zeros; zero digits of `x` sort to
the low end of the descending number and the high end of the ascending number, as in the OEIS
example of A165051). An n-digit number is an `x` with `6^(n-1) ≤ x < 6^n`, except that for `n = 1` the
number `0` is also counted as a 1-digit number (this matches the data, e.g. `a 1 = 1`).
-/

namespace OMA.S_oeis_a165066

/-- The base-6 Kaprekar map A165051: digits sorted descending minus digits sorted ascending.
`Nat.digits` is little-endian, so the descending number has its digit list sorted increasingly. -/
def kap (x : ℕ) : ℕ :=
  Nat.ofDigits 6 ((Nat.digits 6 x).insertionSort (· ≤ ·)) -
    Nat.ofDigits 6 ((Nat.digits 6 x).insertionSort (· ≥ ·))

/-- A165066(n): the number of n-digit base-6 numbers `x` (including `0` when `n = 1`) with
`kap x = x`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (6 ^ n)).filter (fun x => (n = 1 ∨ 6 ^ (n - 1) ≤ x) ∧ kap x = x)).card

open PowerSeries in
theorem main :
    (∀ n : ℕ, 15 < n → (a n : ℤ) = -(a (n - 1) : ℤ) + a (n - 3) + 2 * a (n - 4) + 2 * a (n - 5) + a (n - 6) - a (n - 7)
        - 2 * a (n - 8) - 2 * a (n - 9) - a (n - 10) + a (n - 12) + a (n - 13)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      X * (-X ^ 14 + X ^ 8 - X ^ 5 + X ^ 4 - X ^ 2 - X - 1) := by
  sorry

end OMA.S_oeis_a165066
