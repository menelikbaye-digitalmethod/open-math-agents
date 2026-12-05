import Mathlib

/-!
# A282913: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 526', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Feb 25 2017).

Source: https://oeis.org/A282913

Conjectures from Colin Barker, Feb 25 2017, stated below as one conjunction:
* a(n) = a(n-1) + 16*a(n-4) - 16*a(n-5) for n>5.
* G.f.: (1 + 2*x + 4*x^2 + 6*x^3 - 4*x^4 + 2*x^5) / ((1 - x)*(1 - 2*x)*(1 + 2*x)*(1 + 4*x^2)).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a282913

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A282913(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 526 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℚ) = a (n - 1) + 16 * a (n - 4) - 16 * a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) : PowerSeries ℚ) = 1 + 2 * X + 4 * X ^ 2 + 6 * X ^ 3 - 4 * X ^ 4 + 2 * X ^ 5) := by
  sorry

end OMA.S_oeis_a282913
