import Mathlib

/-!
# A270681: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by 'Rule 190', based on the 5-celled von Neumann neighborhood.

Status: false as stated (the recurrence, claimed for n > 4, fails at n = 6: a(6) = 60, while a(5) + 2*a(4) - 2*a(3) - a(2) + a(1) = 61; it holds from n = 7 on, as the generating function implies), kept as the target of a disproof. The closed forms and the generating function agree with the automaton.

Source: https://oeis.org/A270681

Conjectures from Colin Barker, Mar 21 2016, stated below as one conjunction:
* a(n) = 3/2*(-1+(-1)^n)-(-5+(-1)^n)*n+n^2 for n>1.
* a(n) = n^2+4*n for n>1 and even.
* a(n) = n^2+6*n-3 for n>1 and odd.
* a(n) = a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5) for n>4.
* G.f.: (1+4*x+5*x^2+4*x^3-5*x^4-x^6) / ((1-x)^3*(1+x)^2).

Conventions (as in Wolfram's numbering and the OEIS program, and as in the merged statement of the sibling
entry A270683): the automaton runs on the integer lattice Z^2, starting from one ON cell at (0, 0) on an
all-OFF background, and the rule is applied to every cell at each step: the new value of a cell is bit
c + 2s of the code, where c is its old value and s the number of ON cells among its four neighbours.
Offset 0: a(n) is the number of ON cells in the square [-n, n] x [-n, n] after n steps.
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a270681

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- The number of ON cells in the square `[-t, t] × [-t, t]` after `t` steps. -/
def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

/-- A270681(n): the number of ON cells after n steps of Rule 190. -/
def a (n : ℕ) : ℤ := onCount 190 n

open PowerSeries in
theorem main :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = 3 / 2 * (-1 + (-1) ^ n) - (-5 + (-1) ^ n) * n + n ^ 2) ∧
    (∀ n : ℕ, 1 < n → Even n → (a n : ℚ) = n ^ 2 + 4 * n) ∧
    (∀ n : ℕ, 1 < n → Odd n → (a n : ℚ) = n ^ 2 + 6 * n - 3) ∧
    (∀ n : ℕ, 4 < n → (a n : ℚ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^3 * (1 + X)^2 : PowerSeries ℚ) = 1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6) := by
  sorry

end OMA.S_oeis_a270681
