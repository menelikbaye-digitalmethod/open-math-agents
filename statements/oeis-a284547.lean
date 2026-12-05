import Mathlib

/-!
# A284547: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 998', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A284547

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = 2*a(n-1) + a(n-8) - 2*a(n-9) for n > 25.
* G.f.: (1024*x^25 + 512*x^24 + 6400*x^22 - 768*x^21 + 768*x^20 + 1024*x^17 + 512*x^16 - 256*x^15 + 1536*x^14 - 512*x^13 + 256*x^11 - 2*x^8 + x^7 - x^6 + x^5 - x^4 + x^3 - x^2 + x + 1)/(2*x^9 - x^8 - 2*x + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a284547

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A284547(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 998 n k 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 25 < n → (a n : ℚ) = 2 * a (n - 1) + a (n - 8) - 2 * a (n - 9)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (2 * X ^ 9 - X ^ 8 - 2 * X + 1 : PowerSeries ℚ) = 1024 * X ^ 25 + 512 * X ^ 24 + 6400 * X ^ 22 - 768 * X ^ 21 + 768 * X ^ 20 + 1024 * X ^ 17 + 512 * X ^ 16 - 256 * X ^ 15 + 1536 * X ^ 14 - 512 * X ^ 13 + 256 * X ^ 11 - 2 * X ^ 8 + X ^ 7 - X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + X + 1) := by
  sorry

end OMA.S_oeis_a284547
