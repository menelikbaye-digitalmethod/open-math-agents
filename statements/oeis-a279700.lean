import Mathlib

/-!
# A279700: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 185', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 04 2024).

Source: https://oeis.org/A279700

Conjectures from Chai Wah Wu, May 04 2024, stated below as one conjunction:
* a(n) = a(n-2) + 256*a(n-8) - 256*a(n-10) for n > 27.
* G.f.: (2048*x^27 + 2048*x^26 - 768*x^25 - 1536*x^24 - 6400*x^23 - 3328*x^22 + 1536*x^21 + 2560*x^20 + 5112*x^19 - 5128*x^18 - 2045*x^17 + 1286*x^16 + 25*x^15 + 525*x^14 - 6*x^13 - 778*x^12 + 236*x^11 + 20*x^10 + 72*x^9 - 20*x^8 + 16*x^7 + 62*x^6 + 4*x^5 + 18*x^4 + 4*x^2 + 1)/(256*x^10 - 256*x^8 - x^2 + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a279700

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A279700(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 185 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 27 < n → (a n : ℚ) = a (n - 2) + 256 * a (n - 8) - 256 * a (n - 10)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (256 * X ^ 10 - 256 * X ^ 8 - X ^ 2 + 1 : PowerSeries ℚ) = 2048 * X ^ 27 + 2048 * X ^ 26 - 768 * X ^ 25 - 1536 * X ^ 24 - 6400 * X ^ 23 - 3328 * X ^ 22 + 1536 * X ^ 21 + 2560 * X ^ 20 + 5112 * X ^ 19 - 5128 * X ^ 18 - 2045 * X ^ 17 + 1286 * X ^ 16 + 25 * X ^ 15 + 525 * X ^ 14 - 6 * X ^ 13 - 778 * X ^ 12 + 236 * X ^ 11 + 20 * X ^ 10 + 72 * X ^ 9 - 20 * X ^ 8 + 16 * X ^ 7 + 62 * X ^ 6 + 4 * X ^ 5 + 18 * X ^ 4 + 4 * X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a279700
