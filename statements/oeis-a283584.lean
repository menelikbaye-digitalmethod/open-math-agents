import Mathlib

/-!
# A283584: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 646', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Mar 12 2017).

Source: https://oeis.org/A283584

Conjectures from Colin Barker, Mar 12 2017, stated below as one conjunction:
* G.f.: (1 + 3*x + x^2 - x^3 + x^4 - x^5 - 15*x^6 + 47*x^7 - 16*x^8 - 84*x^9 + 256*x^10 - 256*x^11) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)*(1 + x^2)*(1 + x^4)).
* a(n) = 4*a(n-2) + a(n-8) - 4*a(n-10) for n>11.

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a283584

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A283584(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 646 n k 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) = 1 + 3 * X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 - 15 * X ^ 6 + 47 * X ^ 7 - 16 * X ^ 8 - 84 * X ^ 9 + 256 * X ^ 10 - 256 * X ^ 11) ∧
    (∀ n : ℕ, 11 < n → (a n : ℚ) = 4 * a (n - 2) + a (n - 8) - 4 * a (n - 10)) := by
  sorry

end OMA.S_oeis_a283584
