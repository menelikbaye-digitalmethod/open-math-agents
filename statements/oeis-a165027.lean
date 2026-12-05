import Mathlib

/-!
# A165027: Number of n-digit fixed points under the base-4 Kaprekar map A165012.

Source: https://oeis.org/A165027 (the map: https://oeis.org/A165012)
Formalization: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Data (offset 1): 1, 0, 1, 1, 0, 3, 1, 3, 3, 5, 3, 8, 5, 9, 8, 12, 9, 16, 12, 18, ...

Formula section of the entry:
Conjectures from Chai Wah Wu, Apr 13 2024:
a(n) = 2*a(n-2) + a(n-3) - a(n-4) - 2*a(n-5) + a(n-7) for n > 8.
G.f.: x*(x^7 - x^6 - 2*x^5 + x^4 + x^2 - 1)/((x - 1)^3*(x + 1)^2*(x^2 + x + 1)).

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

namespace OMA.S_oeis_a165027

open PowerSeries

/-- The number of base-4 digits of `m`; `0` counts as a one-digit number. -/
def numDigits (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 4 m).length

/-- The base-4 Kaprekar map: the digits of `m` in descending order minus the digits of `m` in
ascending order. `Nat.digits` lists digits least significant first, so `Nat.ofDigits` of the
ascending list is the larger number; leading zeros of the ascending arrangement contribute zero. -/
def kaprekar (m : ℕ) : ℕ :=
  let asc := (Nat.digits 4 m).insertionSort (· ≤ ·)
  Nat.ofDigits 4 asc - Nat.ofDigits 4 asc.reverse

/-- `A165027(n)`: the number of `n`-digit fixed points of the base-4 Kaprekar map. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (4 ^ n)).filter (fun m => numDigits m = n ∧ kaprekar m = m)).card

theorem main :
    (∀ n : ℕ, 8 < n → (a n : ℤ) =
        2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + X + 1)) =
      (X * (X ^ 7 - X ^ 6 - 2 * X ^ 5 + X ^ 4 + X ^ 2 - 1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a165027
