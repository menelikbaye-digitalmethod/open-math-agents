import Mathlib

/-!
# A284246: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 841', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 06 2024).

Source: https://oeis.org/A284246

Conjectures from Chai Wah Wu, May 06 2024, stated below as one conjunction:
* a(n) = 4*a(n-2) + a(n-4) - 4*a(n-6) for n > 16.
* G.f.: (4096*x^16 - 1024*x^14 - 4096*x^12 - 1024*x^11 + 768*x^10 + 192*x^9 + 64*x^8 - 8*x^7 - 76*x^6 - 10*x^5 + 5*x^4 + 14*x^3 + 2*x^2 + 1)/(4*x^6 - x^4 - 4*x^2 + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a284246

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A284246(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 0), ..., (n, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 841 n k 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 16 < n → (a n : ℚ) = 4 * a (n - 2) + a (n - 4) - 4 * a (n - 6)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (4 * X ^ 6 - X ^ 4 - 4 * X ^ 2 + 1 : PowerSeries ℚ) = 4096 * X ^ 16 - 1024 * X ^ 14 - 4096 * X ^ 12 - 1024 * X ^ 11 + 768 * X ^ 10 + 192 * X ^ 9 + 64 * X ^ 8 - 8 * X ^ 7 - 76 * X ^ 6 - 10 * X ^ 5 + 5 * X ^ 4 + 14 * X ^ 3 + 2 * X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a284246
