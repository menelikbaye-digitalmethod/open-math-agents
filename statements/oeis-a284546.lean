import Mathlib

/-!
# A284546: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 998', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A284546

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = a(n-1) + 256*a(n-8) - 256*a(n-9) for n > 25.
* G.f.: (-16384*x^25 + 8192*x^24 + 24576*x^23 - 28160*x^22 + 16896*x^21 - 4608*x^20 + 128*x^17 - 64*x^16 + 64*x^15 + 48*x^14 - 16*x^13 + 8*x^11 - 128*x^8 + 128*x^7 + 32*x^6 + 32*x^5 + 8*x^4 + 8*x^3 + 2*x^2 + 2*x + 1)/(256*x^9 - 256*x^8 - x + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a284546

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A284546(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 998 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 25 < n → (a n : ℚ) = a (n - 1) + 256 * a (n - 8) - 256 * a (n - 9)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (256 * X ^ 9 - 256 * X ^ 8 - X + 1 : PowerSeries ℚ) = -16384 * X ^ 25 + 8192 * X ^ 24 + 24576 * X ^ 23 - 28160 * X ^ 22 + 16896 * X ^ 21 - 4608 * X ^ 20 + 128 * X ^ 17 - 64 * X ^ 16 + 64 * X ^ 15 + 48 * X ^ 14 - 16 * X ^ 13 + 8 * X ^ 11 - 128 * X ^ 8 + 128 * X ^ 7 + 32 * X ^ 6 + 32 * X ^ 5 + 8 * X ^ 4 + 8 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1) := by
  sorry

end OMA.S_oeis_a284546
