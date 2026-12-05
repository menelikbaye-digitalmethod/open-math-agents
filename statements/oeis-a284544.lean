import Mathlib

/-!
# A284544: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 998', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A284544

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = a(n-1) + 100000000*a(n-8) - 100000000*a(n-9) for n > 25.
* G.f.: (-900000000000000*x^25 + 810000000000000*x^24 + 190000000000000*x^23 - 110999000000000*x^22 + 12009000000000*x^21 - 1009000000000*x^20 + 10000000*x^17 - 9000000*x^16 + 9000000*x^15 + 110000*x^14 - 10000*x^13 + 1000*x^11 - 10000000*x^8 + 10000000*x^7 + 900000*x^6 + 100000*x^5 + 9000*x^4 + 1000*x^3 + 90*x^2 + 10*x + 1)/(100000000*x^9 - 100000000*x^8 - x + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a284544

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A284544(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 998 n ((k : ℤ) - n) 0 then (10 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 25 < n → (a n : ℚ) = a (n - 1) + 100000000 * a (n - 8) - 100000000 * a (n - 9)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (100000000 * X ^ 9 - 100000000 * X ^ 8 - X + 1 : PowerSeries ℚ) = -900000000000000 * X ^ 25 + 810000000000000 * X ^ 24 + 190000000000000 * X ^ 23 - 110999000000000 * X ^ 22 + 12009000000000 * X ^ 21 - 1009000000000 * X ^ 20 + 10000000 * X ^ 17 - 9000000 * X ^ 16 + 9000000 * X ^ 15 + 110000 * X ^ 14 - 10000 * X ^ 13 + 1000 * X ^ 11 - 10000000 * X ^ 8 + 10000000 * X ^ 7 + 900000 * X ^ 6 + 100000 * X ^ 5 + 9000 * X ^ 4 + 1000 * X ^ 3 + 90 * X ^ 2 + 10 * X + 1) := by
  sorry

end OMA.S_oeis_a284544
