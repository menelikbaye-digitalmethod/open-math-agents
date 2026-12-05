import Mathlib

/-!
# A164735: Number of n-digit cycles of length 3 under the Kaprekar map A151949.

Source: https://oeis.org/A164735 (the map: https://oeis.org/A151949)
Formalization: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Data (offset 1): 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 10, 0, 20, 0, 36, 0, 60, 1, 94, ...

Formula section of the entry:
Conjectures from Chai Wah Wu, Apr 13 2024:
a(n) = 4*a(n-2) - 6*a(n-4) + 5*a(n-6) - 5*a(n-8) + a(n-9) + 6*a(n-10) - 4*a(n-11) - 4*a(n-12)
  + 6*a(n-13) + a(n-14) - 5*a(n-15) + 5*a(n-17) - 6*a(n-19) + 4*a(n-21) - a(n-23) for n > 25.
G.f.: x*(-x^24 + x^22 + x^18 - x^16 + x^15 - x^13 + x^7)/((x - 1)^6*(x + 1)^5*(x^2 - x + 1)
  *(x^2 + x + 1)^2*(x^6 + x^3 + 1)).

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
* A cycle of length 3 of `n`-digit numbers is an orbit of exact period 3 all of whose members are
  `n`-digit numbers (an image with fewer digits leaves the class). Each cycle is counted once, through
  its least member (`IsRep`).
-/

namespace OMA.S_oeis_a164735

open PowerSeries

/-- The number of base-10 digits of `m`; `0` counts as a one-digit number. -/
def numDigits (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 10 m).length

/-- The base-10 Kaprekar map: the digits of `m` in descending order minus the digits of `m` in
ascending order. `Nat.digits` lists digits least significant first, so `Nat.ofDigits` of the
ascending list is the larger number; leading zeros of the ascending arrangement contribute zero. -/
def kaprekar (m : ℕ) : ℕ :=
  let asc := (Nat.digits 10 m).insertionSort (· ≤ ·)
  Nat.ofDigits 10 asc - Nat.ofDigits 10 asc.reverse

/-- `x` is the least member of a cycle of exact length 3 of the Kaprekar map whose members all have
`n` digits. -/
abbrev IsRep (n x : ℕ) : Prop :=
  numDigits x = n ∧ kaprekar^[3] x = x ∧ (∀ j ∈ Finset.Ico 1 3, kaprekar^[j] x ≠ x) ∧
    ∀ j < 3, numDigits (kaprekar^[j] x) = n ∧ x ≤ kaprekar^[j] x

/-- `A164735(n)`: the number of cycles of length 3 of `n`-digit numbers under the Kaprekar map. -/
def a (n : ℕ) : ℕ := ((Finset.range (10 ^ n)).filter (fun x => IsRep n x)).card

theorem main :
    (∀ n : ℕ, 25 < n → (a n : ℤ) =
        4 * a (n - 2) - 6 * a (n - 4) + 5 * a (n - 6) - 5 * a (n - 8) + a (n - 9) + 6
        * a (n - 10) - 4 * a (n - 11) - 4 * a (n - 12) + 6 * a (n - 13) + a (n - 14) -
        5 * a (n - 15) + 5 * a (n - 17) - 6 * a (n - 19) + 4 * a (n - 21) - a (n - 23)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 6 * (X + 1) ^ 5 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 6 + X ^ 3 + 1)) =
      (X * (-X ^ 24 + X ^ 22 + X ^ 18 - X ^ 16 + X ^ 15 - X ^ 13 + X ^ 7) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a164735
