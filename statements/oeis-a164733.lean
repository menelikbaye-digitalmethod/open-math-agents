import Mathlib

/-!
# A164733: Number of n-digit fixed points under the Kaprekar map A151949.

Source: https://oeis.org/A164733 (the map: https://oeis.org/A151949)
Formalization: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Data (offset 1): 1, 0, 1, 1, 0, 2, 0, 2, 2, 3, 1, 5, 1, 6, 2, 8, 2, 12, 3, 14, ...

Formula section of the entry:
Conjectures from Chai Wah Wu, Apr 13 2024:
a(n) = a(n-2) + a(n-6) - a(n-8) + a(n-9) - a(n-11) + a(n-14) - a(n-15) - a(n-16) + a(n-17) - a(n-20)
  + a(n-22) - a(n-23) + a(n-25) + a(n-29) - a(n-31) for n > 33.
G.f.: x*(-x^32 + x^31 - x^29 + x^28 - x^27 + x^26 - x^24 + 2*x^23 - x^22 + x^21 + x^20 + 2*x^18 - x^17
  + x^16 + 2*x^15 - 3*x^14 + 2*x^13 - x^12 + x^11 - x^9 + 2*x^8 - x^6 + x^5 - x^4 + x^3 + 1)/(x^31 - x^29
  - x^25 + x^23 - x^22 + x^20 - x^17 + x^16 + x^15 - x^14 + x^11 - x^9 + x^8 - x^6 - x^2 + 1).

Status: the entry also records (Yukihiro Kimura, Nov 13 2026) that the g.f.
x + x^3/(1-x^3) + x^4/(1-x^2) + x^9/((1-x^2)*(1-x^9)) + x^23/((1-x^9)*(1-x^14))
  + x^8/((1-x^2)^2*(1-x^6)*(1-x^9)),
which counts the five classes T_1, ..., T_5 of Haruo Iwasaki, A new classification of the Kaprekar
numbers, Fibonacci Quart. 62 (2024), no. 4, 275-281, equals Wu's g.f., so both conjectures are true
on paper. This file states Wu's two conjectures as written.

## Encoding

* `kaprekar` is the map of the entry's map sequence: digits sorted into descending order minus digits
  sorted into ascending order, using the digits of `m` without leading zeros; the subtraction never
  truncates.
* An `n`-digit number has exactly `n` digits; `0` is a one-digit number. Every `n`-digit number is
  below `b ^ n`, so counting inside `Finset.range (b ^ n)` misses nothing. There are no `0`-digit
  numbers, so `a 0 = 0`, the `x ^ 0` coefficient of the g.f.
* Both conjectures of the entry are stated, as a conjunction. The g.f. `N(x) / D(x)` is stated as the
  identity `A(x) * D(x) = N(x)` in `ℤ⟦X⟧` with `N` and `D` copied verbatim from the entry; `D` has
  constant term `1` or `-1`, a unit, so this is equivalent to `A = N / D`.
* Checked by computation before submission: the g.f. reproduces every listed term (with `a 0 = 0`),
  the recurrence holds at every listed `n` in its range, and `a` reproduces the first listed terms.
-/

namespace OMA.S_oeis_a164733

open PowerSeries

/-- The number of base-10 digits of `m`; `0` counts as a one-digit number. -/
def numDigits (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 10 m).length

/-- The base-10 Kaprekar map: the digits of `m` in descending order minus the digits of `m` in
ascending order. `Nat.digits` lists digits least significant first, so `Nat.ofDigits` of the
ascending list is the larger number; leading zeros of the ascending arrangement contribute zero. -/
def kaprekar (m : ℕ) : ℕ :=
  let asc := (Nat.digits 10 m).insertionSort (· ≤ ·)
  Nat.ofDigits 10 asc - Nat.ofDigits 10 asc.reverse

/-- `A164733(n)`: the number of `n`-digit fixed points of the base-10 Kaprekar map. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun m => numDigits m = n ∧ kaprekar m = m)).card

theorem main :
    (∀ n : ℕ, 33 < n → (a n : ℤ) =
        a (n - 2) + a (n - 6) - a (n - 8) + a (n - 9) - a (n - 11) + a (n - 14) - a (n
        - 15) - a (n - 16) + a (n - 17) - a (n - 20) + a (n - 22) - a (n - 23) + a (n
        - 25) + a (n - 29) - a (n - 31)) ∧
    mk (fun n => (a n : ℤ)) * (X ^ 31 - X ^ 29 - X ^ 25 + X ^ 23 - X ^ 22 + X ^ 20 - X ^ 17 + X ^ 16 + X ^ 15 - X ^ 14 + X ^ 11 -
        X ^ 9 + X ^ 8 - X ^ 6 - X ^ 2 + 1) =
      (X * (-X ^ 32 + X ^ 31 - X ^ 29 + X ^ 28 - X ^ 27 + X ^ 26 - X ^ 24 + 2 * X ^ 23 - X ^ 22 + X ^ 21 +
        X ^ 20 + 2 * X ^ 18 - X ^ 17 + X ^ 16 + 2 * X ^ 15 - 3 * X ^ 14 + 2 * X ^ 13 - X ^ 12 + X ^ 11 -
        X ^ 9 + 2 * X ^ 8 - X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 + 1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a164733
