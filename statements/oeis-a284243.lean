import Mathlib

/-!
# A284243: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 841', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A284243

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = a(n-2) + 10000*a(n-4) - 10000*a(n-6) for n > 16.
* G.f.: (10000*x^16 - 10000*x^14 - x^12 - 10*x^11 - 99*x^10 - 990*x^9 + 100*x^8 - 10000*x^7 + 9899*x^6 + 10990*x^5 - 8900*x^4 + 111*x^3 + 10*x^2 + 1)/(10000*x^6 - 10000*x^4 - x^2 + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a284243

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A284243(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 841 n ((k : ℤ) - n) 0 then (10 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 16 < n → (a n : ℚ) = a (n - 2) + 10000 * a (n - 4) - 10000 * a (n - 6)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (10000 * X ^ 6 - 10000 * X ^ 4 - X ^ 2 + 1 : PowerSeries ℚ) = 10000 * X ^ 16 - 10000 * X ^ 14 - X ^ 12 - 10 * X ^ 11 - 99 * X ^ 10 - 990 * X ^ 9 + 100 * X ^ 8 - 10000 * X ^ 7 + 9899 * X ^ 6 + 10990 * X ^ 5 - 8900 * X ^ 4 + 111 * X ^ 3 + 10 * X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a284243
