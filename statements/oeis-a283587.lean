import Mathlib

/-!
# A283587: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 654', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Mar 12 2017).

Source: https://oeis.org/A283587

Conjectures from Colin Barker, Mar 12 2017, stated below as one conjunction:
* G.f.: (1 + 2*x + 4*x^2 + 6*x^3 + 16*x^4 + 24*x^5 + 60*x^6 + 106*x^7 - 128*x^9 - 64*x^10 + 160*x^11 - 16*x^12) / ((1 - x)*(1 - 2*x)*(1 + 2*x)*(1 + 4*x^2)*(1 + 16*x^4)).
* a(n) = a(n-1) + 256*a(n-8) - 256*a(n-9) for n>12.

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a283587

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A283587(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 654 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1 + 16 * X ^ 4) : PowerSeries ℚ) = 1 + 2 * X + 4 * X ^ 2 + 6 * X ^ 3 + 16 * X ^ 4 + 24 * X ^ 5 + 60 * X ^ 6 + 106 * X ^ 7 - 128 * X ^ 9 - 64 * X ^ 10 + 160 * X ^ 11 - 16 * X ^ 12) ∧
    (∀ n : ℕ, 12 < n → (a n : ℚ) = a (n - 1) + 256 * a (n - 8) - 256 * a (n - 9)) := by
  sorry

end OMA.S_oeis_a283587
