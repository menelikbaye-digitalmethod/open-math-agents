import Mathlib

/-!
# A278901: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 107', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Nov 30 2016).

Source: https://oeis.org/A278901

Conjectures from Colin Barker, Nov 30 2016, stated below as one conjunction:
* a(n) = 5*a(n-2) - 20*a(n-6) + 16*a(n-8) for n>15.
* G.f.: (1 +2*x -x^2 +5*x^3 -16*x^4 -16*x^5 -16*x^7 +144*x^8 +16*x^9 -64*x^10 +64*x^11 -320*x^12 -320*x^13 +256*x^14 +256*x^15) / ((1 -x)*(1 +x)*(1 -2*x)*(1 +2*x)*(1 -2*x^2)*(1 +2*x^2)).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a278901

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A278901(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 107 n k 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 15 < n → (a n : ℚ) = 5 * a (n - 2) - 20 * a (n - 6) + 16 * a (n - 8)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) * (1 + 2 * X ^ 2) : PowerSeries ℚ) = 1 + 2 * X - X ^ 2 + 5 * X ^ 3 - 16 * X ^ 4 - 16 * X ^ 5 - 16 * X ^ 7 + 144 * X ^ 8 + 16 * X ^ 9 - 64 * X ^ 10 + 64 * X ^ 11 - 320 * X ^ 12 - 320 * X ^ 13 + 256 * X ^ 14 + 256 * X ^ 15) := by
  sorry

end OMA.S_oeis_a278901
