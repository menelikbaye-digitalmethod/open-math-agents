import Mathlib

/-!
# A281736: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 390', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 05 2024).

Source: https://oeis.org/A281736

Conjectures from Chai Wah Wu, May 05 2024, stated below as one conjunction:
* a(n) = a(n-2) for n > 25.
* G.f.: (110000000000000000000000*x^25 + 10000000000000000000000*x^24 - 109000000000000000000000*x^23 - 9900000000000000000000*x^22 - 990000000000000000000*x^21 - 99000000000000000000*x^20 - 9900000000000000000*x^19 - 990000000000000000*x^18 - 99000000000000000*x^17 - 9900000000000000*x^16 - 990000000000000*x^15 - 99000000000000*x^14 - 9900000000000*x^13 - 990000000000*x^12 - 99889000000*x^11 - 9999000000*x^10 - 100000000*x^9 - 10900000*x^7 - 990000*x^6 - 100000*x^5 - 10000*x^4 - 100*x^3 - 11*x - 1)/(x^2 - 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a281736

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A281736(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 390 n k 0 then (10 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 25 < n → (a n : ℚ) = a (n - 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 2 - 1 : PowerSeries ℚ) = 110000000000000000000000 * X ^ 25 + 10000000000000000000000 * X ^ 24 - 109000000000000000000000 * X ^ 23 - 9900000000000000000000 * X ^ 22 - 990000000000000000000 * X ^ 21 - 99000000000000000000 * X ^ 20 - 9900000000000000000 * X ^ 19 - 990000000000000000 * X ^ 18 - 99000000000000000 * X ^ 17 - 9900000000000000 * X ^ 16 - 990000000000000 * X ^ 15 - 99000000000000 * X ^ 14 - 9900000000000 * X ^ 13 - 990000000000 * X ^ 12 - 99889000000 * X ^ 11 - 9999000000 * X ^ 10 - 100000000 * X ^ 9 - 10900000 * X ^ 7 - 990000 * X ^ 6 - 100000 * X ^ 5 - 10000 * X ^ 4 - 100 * X ^ 3 - 11 * X - 1) := by
  sorry

end OMA.S_oeis_a281736
