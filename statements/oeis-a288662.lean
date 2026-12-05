import Mathlib

/-!
# A288662: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 493', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Jun 13 2017).

Source: https://oeis.org/A288662

Conjectures from Colin Barker, Jun 13 2017, stated below as one conjunction:
* G.f.: (1 + x - 11*x^2 - 100*x^3 + 1010*x^4 - 1000*x^6) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)*(1 - 10*x^2)).
* a(n) = 111*a(n-2) - 1110*a(n-4) + 1000*a(n-6) for n>6.

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 1), ..., (n, n).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a288662

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A288662(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 1), ..., (n, n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 493 n k k then (10 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℚ) = 1 + X - 11 * X ^ 2 - 100 * X ^ 3 + 1010 * X ^ 4 - 1000 * X ^ 6) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6)) := by
  sorry

end OMA.S_oeis_a288662
