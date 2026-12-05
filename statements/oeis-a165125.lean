import Mathlib

/-!
# OEIS A165125: number of n-digit fixed points under the base-9 Kaprekar map

Source: https://oeis.org/A165125
Credit: Sudharsan Rajendiran

A165125(n) is the number of n-digit fixed points under the base-9 Kaprekar map A165110 (offset 1). The
base-9 Kaprekar map sends `x` to (the number whose base-9 digits are those of `x` sorted into
descending order) minus (the number whose base-9 digits are those of `x` sorted into ascending
order). Chai Wah Wu conjectured (Apr 2024) the recurrence
`a(n) = a(n-2) - a(n-3) + a(n-5) - a(n-6) + a(n-8) + a(n-15) - a(n-17) + a(n-18) - a(n-20) + a(n-21) - a(n-23)` for `n > 24` and the g.f.
`x(x^23 + x^22 - x^21 + x^20 + 2x^19 - x^18 + x^17 + 3x^16 - 2x^15 + 3x^13 - x^12 + 2x^10 - x^9 + 2x^7 - x^5 + x^4 + x^3 - x^2 + 1)/(x^23 - x^21 + x^20 - x^18 + x^17 - x^15 - x^8 + x^6 - x^5 + x^3 - x^2 + 1)`.
We state both: the recurrence over `ℤ` for `n > 24`, and the g.f. as an identity of formal power
series over `ℤ` with the denominator multiplied across, the series being `Sum_{n>=1} a(n) x^n`
(coefficient `0` at `n = 0`, matching the factor `x`).

Conventions: digits are taken with `Nat.digits 9` (no leading zeros; zero digits of `x` sort to
the low end of the descending number and the high end of the ascending number, as in the OEIS
example of A165110). An n-digit number is an `x` with `9^(n-1) ≤ x < 9^n`, except that for `n = 1` the
number `0` is also counted as a 1-digit number (this matches the data, e.g. `a 1 = 1`).
-/

namespace OMA.S_oeis_a165125

/-- The base-9 Kaprekar map A165110: digits sorted descending minus digits sorted ascending.
`Nat.digits` is little-endian, so the descending number has its digit list sorted increasingly. -/
def kap (x : ℕ) : ℕ :=
  Nat.ofDigits 9 ((Nat.digits 9 x).insertionSort (· ≤ ·)) -
    Nat.ofDigits 9 ((Nat.digits 9 x).insertionSort (· ≥ ·))

/-- A165125(n): the number of n-digit base-9 numbers `x` (including `0` when `n = 1`) with
`kap x = x`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (9 ^ n)).filter (fun x => (n = 1 ∨ 9 ^ (n - 1) ≤ x) ∧ kap x = x)).card

open PowerSeries in
theorem main :
    (∀ n : ℕ, 24 < n → (a n : ℤ) = a (n - 2) - a (n - 3) + a (n - 5) - a (n - 6) + a (n - 8) + a (n - 15) - a (n - 17)
        + a (n - 18) - a (n - 20) + a (n - 21) - a (n - 23)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (X ^ 23 - X ^ 21 + X ^ 20 - X ^ 18 + X ^ 17 - X ^ 15 - X ^ 8 + X ^ 6 - X ^ 5 + X ^ 3 - X ^ 2 + 1) =
      X * (X ^ 23 + X ^ 22 - X ^ 21 + X ^ 20 + 2 * X ^ 19 - X ^ 18 + X ^ 17 + 3 * X ^ 16 - 2 * X ^ 15
        + 3 * X ^ 13 - X ^ 12 + 2 * X ^ 10 - X ^ 9 + 2 * X ^ 7 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a165125
