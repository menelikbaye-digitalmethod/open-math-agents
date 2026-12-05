import Mathlib

/-!
# A270085: Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by 'Rule 65', based on the 5-celled von Neumann neighborhood.

Status: false as stated (the recurrence, claimed for n > 8, fails at n = 10: a(10) = 714 while the right side is 710; it holds from n = 11 on, as the generating function implies), kept as the target of a disproof. The closed forms and the generating function agree with the automaton.

Source: https://oeis.org/A270085

Conjectures from Colin Barker, Mar 11 2016, stated below as one conjunction:
* a(n) = 1/4*(-45+(-1)^n)+(35*n)/6-(-1+(-1)^n)*n^2+(2*n^3)/3 for n>3.
* a(n) = (4*n^3+35*n-66)/6 for n>3 and even.
* a(n) = (4*n^3+12*n^2+35*n-69)/6 for n>3 and odd.
* a(n) = a(n-1)+3*a(n-2)-3*a(n-3)-3*a(n-4)+3*a(n-5)+a(n-6)-a(n-7) for n>8.
* G.f.: (1+4*x+2*x^2+24*x^3-3*x^4+4*x^6+4*x^7-8*x^8+4*x^10) / ((1-x)^4*(1+x)^3).

Conventions (as in Wolfram's numbering and the OEIS program, and as in the merged statement of A270683):
the automaton runs on the integer lattice Z^2, starting from one ON cell at (0, 0) on an all-OFF background,
and the rule is applied to every cell at each step: the new value of a cell is bit c + 2s of the code, where
c is its old value and s the number of ON cells among its four neighbours. `onCount 65 t` is the number of ON
cells in the square [-t, t] x [-t, t] after t steps (the n-th term of A269782). Offset 0.
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a270085

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- The number of ON cells in the square `[-t, t] × [-t, t]` after `t` steps. -/
def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

/-- A270085(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (onCount 65 k : ℤ)

open PowerSeries in
theorem main :
    (∀ n : ℕ, 3 < n → (a n : ℚ) = 1 / 4 * (-45 + (-1) ^ n) + (35 * n) / 6 - (-1 + (-1) ^ n) * n ^ 2 + (2 * n ^ 3) / 3) ∧
    (∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = (4 * n ^ 3 + 35 * n - 66) / 6) ∧
    (∀ n : ℕ, 3 < n → Odd n → (a n : ℚ) = (4 * n ^ 3 + 12 * n ^ 2 + 35 * n - 69) / 6) ∧
    (∀ n : ℕ, 8 < n → (a n : ℚ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^4 * (1 + X)^3 : PowerSeries ℚ) = 1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10) := by
  sorry

end OMA.S_oeis_a270085
