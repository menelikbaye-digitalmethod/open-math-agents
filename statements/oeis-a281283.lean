import Mathlib

/-!
# A281283: Decimal representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 350', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Chai Wah Wu, May 05 2024).

Source: https://oeis.org/A281283

Conjectures from Chai Wah Wu, May 05 2024, stated below as one conjunction:
* a(n) = 17*a(n-4) - 16*a(n-8) for n > 23.
* G.f.: (-384*x^23 + 448*x^22 - 64*x^21 - 384*x^20 + 120*x^19 + 4*x^18 + 4*x^17 + 472*x^16 - 208*x^15 - 8*x^14 - 12*x^12 + 12*x^11 - x^10 - 2*x^9 + x^8 - 10*x^7 + 8*x^6 + x^5 + 10*x^4 + 13*x^3 + 6*x^2 + 3*x + 1)/(16*x^8 - 17*x^4 + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a281283

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A281283(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 350 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (∀ n : ℕ, 23 < n → (a n : ℚ) = 17 * a (n - 4) - 16 * a (n - 8)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (16 * X ^ 8 - 17 * X ^ 4 + 1 : PowerSeries ℚ) = -384 * X ^ 23 + 448 * X ^ 22 - 64 * X ^ 21 - 384 * X ^ 20 + 120 * X ^ 19 + 4 * X ^ 18 + 4 * X ^ 17 + 472 * X ^ 16 - 208 * X ^ 15 - 8 * X ^ 14 - 12 * X ^ 12 + 12 * X ^ 11 - X ^ 10 - 2 * X ^ 9 + X ^ 8 - 10 * X ^ 7 + 8 * X ^ 6 + X ^ 5 + 10 * X ^ 4 + 13 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1) := by
  sorry

end OMA.S_oeis_a281283
