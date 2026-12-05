import Mathlib

/-!
# A282609: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 489', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 05 2024).

Source: https://oeis.org/A282609

Conjectures from Chai Wah Wu, May 05 2024, stated below as one conjunction:
* a(n) = 4*a(n-2) + a(n-4) - 4*a(n-6) for n > 13.
* G.f.: (512*x^13 - 288*x^9 - 96*x^8 - 32*x^7 - 8*x^6 + 22*x^5 - 2*x^4 + 2*x^3 + 3*x^2 + 1)/(4*x^6 - x^4 - 4*x^2 + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a282609

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A282609(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 489 n k 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 13 < n → (a n : ℚ) = 4 * a (n - 2) + a (n - 4) - 4 * a (n - 6)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (4 * X ^ 6 - X ^ 4 - 4 * X ^ 2 + 1 : PowerSeries ℚ) = 512 * X ^ 13 - 288 * X ^ 9 - 96 * X ^ 8 - 32 * X ^ 7 - 8 * X ^ 6 + 22 * X ^ 5 - 2 * X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a282609
