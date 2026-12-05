import Mathlib

/-!
# OEIS A164736: Number of n-digit cycles of length 5 under the Kaprekar map

Source: https://oeis.org/A164736
Credit: Sudharsan Rajendiran

A164736(n) (offset 1) is the number of cycles of length 5 under the Kaprekar map A151949,
`x -> (x with digits sorted into descending order) - (x with digits sorted into ascending order)`,
all of whose elements are n-digit numbers. Chai Wah Wu conjectured (Apr 13 2024) the recurrence
`a(n) = a(n-1) + a(n-2) - 2a(n-3) + a(n-4) + a(n-5) - 2a(n-6) + a(n-7) + a(n-8) - a(n-9)` for
`n > 15`, and the g.f. `x^11 (x^2 + 1)(x^2 - x + 1)/((x - 1)^2 (x + 1)(x^6 + x^3 + 1))`. We state both, the g.f. as an identity of formal power series over `ℚ` with the
denominator multiplied across; the series is `Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: as in A151949, leading zeros of the ascending arrangement are dropped (so the map
can leave the n-digit range; the cycle must stay inside it). An n-digit number is an `x` with
`(Nat.digits 10 x).length = n`. A cycle of length 5 is the orbit of a point of minimal period 5;
each such cycle contains exactly 5 points, so the number of cycles is the number of such points
divided by 5.
-/

namespace OMA.S_oeis_a164736

/-- The Kaprekar map A151949: digits sorted descending minus digits sorted ascending. (`Nat.digits`
is little-endian, so sorting the digit list ascending gives the descending arrangement.) -/
def K (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (a ≤ b)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (b ≤ a))

open Classical in
/-- The points of minimal period 5 under `K` whose whole orbit consists of n-digit numbers. -/
noncomputable def pts (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun x =>
    Function.minimalPeriod K x = 5 ∧ ∀ i < 5, (Nat.digits 10 (K^[i] x)).length = n

/-- A164736(n): the number of n-digit cycles of length 5 under the Kaprekar map. -/
noncomputable def a (n : ℕ) : ℕ := (pts n).card / 5

open PowerSeries in
theorem main :
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 3) + a (n - 4) + a (n - 5) - 2 * a (n - 6)
        + a (n - 7) + a (n - 8) - a (n - 9)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) * (X ^ 6 + X ^ 3 + 1)) =
      X ^ 11 * (X ^ 2 + 1) * (X ^ 2 - X + 1) := by
  sorry

end OMA.S_oeis_a164736
