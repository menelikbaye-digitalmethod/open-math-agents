import Mathlib

/-!
# A165064: Number of cycles of n-digit numbers (including fixed points) under the base-6 Kaprekar map A165051.

Source: https://oeis.org/A165064 (the map: https://oeis.org/A165051)
Formalization: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Data (offset 1): 1, 0, 1, 1, 2, 4, 1, 5, 2, 7, 3, 9, 4, 13, 7, 17, 8, 24, 11, 30, ...

Formula section of the entry:
G.f.: x*(1 + x + 2*x^5 - 2*x^7 - 3*x^8 - 3*x^9 - x^10 + 2*x^11 + 4*x^12 + 4*x^13 + 4*x^14 + x^15
  - 3*x^16 - 3*x^17 - 2*x^18 - x^19 + x^21 + x^22) / ((1 - x)^4*(1 + x)^3*(1 + x^2)*(1 + x + x^2)
  *(1 + x + x^2 + x^3 + x^4)) (conjectured). - Colin Barker, Jun 01 2017

## Encoding

* `kaprekar` is the map of A165051: base-6 digits sorted into descending order minus digits sorted
  into ascending order, using the digits of `m` without leading zeros; the subtraction never
  truncates.
* An `n`-digit number has exactly `n` base-6 digits; `0` is a one-digit number. A cycle of `n`-digit
  numbers is a cycle of the map (of any length, fixed points included) all of whose members are
  `n`-digit numbers (an image with fewer digits leaves the class). Each cycle is counted once, through
  its least member (`IsRep`). This is the reading of the sibling statement oeis-a165025 (base 4), and
  it reproduces the first 16 listed terms (direct computation).
* There are no `0`-digit numbers, so `a 0 = 0`, the `x ^ 0` coefficient of the g.f. The g.f.
  `N(x) / D(x)` is stated as the identity `A(x) * D(x) = N(x)` in `ℤ⟦X⟧`, with `N` and `D` copied
  verbatim from the entry; `D` has constant term `1`, a unit, so this is equivalent to `A = N / D`.
  Checked by computation: the g.f. reproduces all 64 listed terms.
-/

namespace OMA.S_oeis_a165064

open PowerSeries

/-- The number of base-6 digits of `m`; `0` counts as a one-digit number. -/
def numDigits (m : ℕ) : ℕ := if m = 0 then 1 else (Nat.digits 6 m).length

/-- The base-6 Kaprekar map: the digits of `m` in descending order minus the digits of `m` in
ascending order. `Nat.digits` lists digits least significant first, so `Nat.ofDigits` of the
ascending list is the larger number; leading zeros of the ascending arrangement contribute zero. -/
def kaprekar (m : ℕ) : ℕ :=
  let asc := (Nat.digits 6 m).insertionSort (· ≤ ·)
  Nat.ofDigits 6 asc - Nat.ofDigits 6 asc.reverse

/-- `x` lies on a cycle of `n`-digit numbers and is the least member of that cycle. -/
def IsRep (n x : ℕ) : Prop :=
  numDigits x = n ∧
    (∃ k, 1 ≤ k ∧ kaprekar^[k] x = x ∧ ∀ j < k, numDigits (kaprekar^[j] x) = n) ∧
    ∀ j, x ≤ kaprekar^[j] x

/-- `A165064(n)`: the number of cycles of `n`-digit numbers under the base-6 Kaprekar map. -/
noncomputable def a (n : ℕ) : ℕ := {x : ℕ | IsRep n x}.ncard

theorem main :
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) * (1 + X + X ^ 2) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      (X * (1 + X + 2 * X ^ 5 - 2 * X ^ 7 - 3 * X ^ 8 - 3 * X ^ 9 - X ^ 10 + 2 * X ^ 11 +
        4 * X ^ 12 + 4 * X ^ 13 + 4 * X ^ 14 + X ^ 15 - 3 * X ^ 16 - 3 * X ^ 17 - 2 * X ^ 18 -
        X ^ 19 + X ^ 21 + X ^ 22) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a165064
