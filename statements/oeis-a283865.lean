import Mathlib

/-!
# A283865: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 734', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A283865

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = 2*a(n-1) + a(n-4) - 2*a(n-5) for n > 25.
* G.f.: (-8192*x^25 + 4096*x^24 - 4096*x^23 + 2048*x^22 + 8192*x^21 - 4096*x^20 - 1024*x^16 + 4608*x^15 - 2048*x^14 + 1024*x^12 - 256*x^10 + 256*x^9 - 128*x^8 + 16*x^7 - 8*x^6 + 16*x^5 - 8*x^4 + x^3 + x^2 + x + 1)/(2*x^5 - x^4 - 2*x + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a283865

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A283865(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 734 n k 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 25 < n → (a n : ℚ) = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (2 * X ^ 5 - X ^ 4 - 2 * X + 1 : PowerSeries ℚ) = -8192 * X ^ 25 + 4096 * X ^ 24 - 4096 * X ^ 23 + 2048 * X ^ 22 + 8192 * X ^ 21 - 4096 * X ^ 20 - 1024 * X ^ 16 + 4608 * X ^ 15 - 2048 * X ^ 14 + 1024 * X ^ 12 - 256 * X ^ 10 + 256 * X ^ 9 - 128 * X ^ 8 + 16 * X ^ 7 - 8 * X ^ 6 + 16 * X ^ 5 - 8 * X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
  sorry

end OMA.S_oeis_a283865
