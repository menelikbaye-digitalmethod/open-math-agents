import Mathlib

/-!
# A283605: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 670', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A283605

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = 10*a(n-1) + a(n-2) - 10*a(n-3) for n > 17.
* G.f.: (-10000000000000*x^17 + 1000000000000*x^16 + 9890000000000*x^15 - 989000000000*x^14 + 109000000000*x^13 - 10900000000*x^12 + 900000000*x^11 - 90000000*x^10 + 100000000*x^9 - 10000000*x^8 + 10000*x^5 - 1000*x^4 + x + 1)/((x - 1)*(x + 1)*(10*x - 1)).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a283605

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A283605(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 670 n k 0 then (10 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 17 < n → (a n : ℚ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (X + 1) * (10 * X - 1) : PowerSeries ℚ) = -10000000000000 * X ^ 17 + 1000000000000 * X ^ 16 + 9890000000000 * X ^ 15 - 989000000000 * X ^ 14 + 109000000000 * X ^ 13 - 10900000000 * X ^ 12 + 900000000 * X ^ 11 - 90000000 * X ^ 10 + 100000000 * X ^ 9 - 10000000 * X ^ 8 + 10000 * X ^ 5 - 1000 * X ^ 4 + X + 1) := by
  sorry

end OMA.S_oeis_a283605
