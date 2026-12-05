import Mathlib

/-!
# A290528: Decimal representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 833', based on the 5-celled von Neumann neighborhood.

Status: false as stated (the recurrence fails at n = 6: a(6) = 7, while the right side is -41), kept as the target of a disproof. The generating function and the two closed forms agree with the automaton.

Source: https://oeis.org/A290528

Conjectures from Colin Barker, Aug 05 2017, stated below as one conjunction:
* G.f.: (1 - 2*x^2 + 10*x^3 - 28*x^4 + 48*x^6 - 32*x^7) / ((1 - x)*(1 - 2*x)*(1 + 2*x)*(1 - 2*x^2)).
* a(n) = 2^(n/2) - 1 for n>2 and even.
* a(n) = 2^(n+1) - 1 for n>2 and odd.
* a(n) = a(n-1) + 6*a(n-2) - 6*a(n-3) - 8*a(n-4) + 8*a(n-5) for n>4.

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too.
Offset 0: a(n) is the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 1), ..., (n, n).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a290528

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- A290528(n): the number whose binary digits, from most to least significant, are the states after n steps of the cells (0, 0), (1, 1), ..., (n, n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 833 n k k then (2 : ℤ) ^ (n - k) else 0

open PowerSeries in
theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 - 2 * X ^ 2 + 10 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 6 - 32 * X ^ 7) ∧
    (∀ n : ℕ, 2 < n → Even n → (a n : ℚ) = 2 ^ (n / 2) - 1) ∧
    (∀ n : ℕ, 2 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 4 < n → (a n : ℚ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a290528
