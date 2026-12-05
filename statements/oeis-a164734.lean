import Mathlib

/-!
# OEIS A164734: number of n-digit 2-cycles of the Kaprekar map

Source: https://oeis.org/A164734
Credit: Sudharsan Rajendiran

A164734(n) is the number of n-digit cycles of length 2 under the Kaprekar map A151949,
`x ↦ (x with digits sorted into descending order) - (x with digits sorted into ascending order)`.
Chai Wah Wu conjectured (Apr 13 2024) the recurrence
`a(n) = a(n-7) + a(n-9) + a(n-14) - a(n-16) - a(n-21) - a(n-23) + a(n-30)` for `n > 41` and the g.f.
`x(-x^40 - x^38 - x^36 + x^33 - x^32 + 2x^31 - x^30 + 2x^29 - x^28 + x^27 + x^25 - x^24 + 2x^23 - x^22
+ 2x^21 - 2x^20 + x^19 - x^16 - x^15 - x^14 + x^13 - x^12 + x^11 - x^4) /
(x^30 - x^23 - x^21 - x^16 + x^14 + x^9 + x^7 - 1)`.
Yukihiro Kimura (Nov 2026) gave the g.f. `x^5 + x^13/(1-x^2) + x^16/((1-x^7)(1-x^9)(1-x^14))`, from the
classification of 2-cycles by Mayne, Shapiro and Van Cott (with Dolan's completeness result), and noted
that it equals Wu's g.f. We state all three claims as a conjunction; the g.f.s are identities of formal
power series over `ℚ` with denominators multiplied across, and the recurrence is over `ℤ`.

Conventions: the Kaprekar map is the unpadded map of A151949 (the ascending arrangement drops leading
zeros). An n-digit 2-cycle is a pair `x < y` of n-digit numbers (`10^(n-1) ≤ x, y < 10^n`) with
`K x = y` and `K y = x`; counting it by its smaller element counts each cycle once. The offset is 1;
our definition gives `a 0 = 0`, matching the factor `x` of the g.f.s.
-/

namespace OMA.S_oeis_a164734

/-- The Kaprekar map A151949. `Nat.digits` is little-endian, so sorting the digit list ascending gives
the number with digits in descending order, and sorting it descending gives the ascending arrangement
(leading zeros dropped). -/
def kap (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≤ ·)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).insertionSort (· ≥ ·))

/-- A164734(n): the number of 2-cycles `{x, y}` (`x < y`) of the Kaprekar map consisting of n-digit
numbers. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
    (fun x => kap x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧ x < kap x ∧ kap (kap x) = x)).card

open PowerSeries in
theorem main :
    (∀ n : ℕ, 41 < n →
      (a n : ℤ) = a (n - 7) + a (n - 9) + a (n - 14) - a (n - 16) - a (n - 21) - a (n - 23) +
        a (n - 30)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) *
        (X ^ 30 - X ^ 23 - X ^ 21 - X ^ 16 + X ^ 14 + X ^ 9 + X ^ 7 - 1) =
      X * (-X ^ 40 - X ^ 38 - X ^ 36 + X ^ 33 - X ^ 32 + 2 * X ^ 31 - X ^ 30 + 2 * X ^ 29 - X ^ 28 +
        X ^ 27 + X ^ 25 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + 2 * X ^ 21 - 2 * X ^ 20 + X ^ 19 - X ^ 16 -
        X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - X ^ 4) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) =
      X ^ 5 * ((1 - X ^ 2) * (1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) +
        X ^ 13 * ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) + X ^ 16 * (1 - X ^ 2) := by
  sorry

end OMA.S_oeis_a164734
