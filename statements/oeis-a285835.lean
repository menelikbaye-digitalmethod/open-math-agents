import Mathlib

/-!
# A285835: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 107', based on the 5-celled von Neumann neighborhood.

Status: false as stated (the recurrence fails at n = 8: a(8) = 240, while 7*a(6) - 14*a(4) + 8*a(2) = 48), kept as the target of a disproof. The generating function and the two closed forms agree with the automaton.

Source: https://oeis.org/A285835

Conjectures from Colin Barker, Apr 28 2017, stated below as one conjunction:
* G.f.: (1+3*x-x^2-6*x^3-16*x^4+16*x^6+192*x^8-448*x^10+256*x^12) / ((1-x)*(1+x)*(1-2*x)*(1+2*x)*(1-2*x^2)).
* a(n) = 2^n - 2^(n/2) for n>6 and even.
* a(n) = 2^(n + 1) - 1 for n>6 and odd.
* a(n) = 7*a(n-2) - 14*a(n-4) + 8*a(n-6) for n>6.

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 1), ..., (n, n).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a285835

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A285835(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 1), ..., (n, n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 107 n k k then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 + 3 * X - X ^ 2 - 6 * X ^ 3 - 16 * X ^ 4 + 16 * X ^ 6 + 192 * X ^ 8 - 448 * X ^ 10 + 256 * X ^ 12) ∧
    (∀ n : ℕ, 6 < n → Even n → (a n : ℚ) = 2 ^ n - 2 ^ (n / 2)) ∧
    (∀ n : ℕ, 6 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6)) := by
  sorry

end OMA.S_oeis_a285835
