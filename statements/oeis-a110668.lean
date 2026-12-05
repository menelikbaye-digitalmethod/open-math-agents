import Mathlib

/-!
# OEIS A110668: generating function of the third row of the array of A110665

Source: https://oeis.org/A110668 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Entry A110668 (offset 0): Sequence is {a(3,n)}, where a(m,n) is defined at sequence A110665.
Data: 0, 1, 3, 3, -3, -15, -27, -32, ... Conjecture (R. J. Mathar, Oct 09 2013):
g.f.: x*(-1+2*x) / ( (x^2-x+1)^2*(x-1)^3 ).
Entry A110665: a(m,0) = 0, a(m,n) = a(m-1,n) + a(m,n-1) and a(0,n) is such that a(n,n) = n for
all n; a(n) = n * A010892(n) where A010892 is the periodic sequence [1,1,0,-1,-1,0]
(F. T. Adams-Watters, May 12 2006).

Formalization notes:
* The first row is taken from the formula of A110665: a(0,n) = n * A010892(n), with A010892
  periodic of period 6 with values 1, 1, 0, -1, -1, 0 for n mod 6 = 0..5.
* The array is a(m, 0) = 0 for m >= 1 and a(m, n) = a(m-1, n) + a(m, n-1) for m, n >= 1.
* The conjecture is stated as the identity G * ((x^2-x+1)^2*(x-1)^3) = x*(2*x-1) in the power
  series ring over the rationals, where G has coefficient a(3,n) at x^n.
* Controls from the entry: rows a(0,n) = 0, 1, 0, -3, -4; a(1,n) = 0, 1, 1, -2, -6;
  a(2,n) = 0, 1, 2, 0, -6; a(3,n) = 0, 1, 3, 3, -3; a(4,n) = 0, 1, 4, 7, 4; the main diagonal
  of the array is 0, 1, 2, 3, 4.
-/

namespace OMA.S_oeis_a110668

/-- A010892(n): the periodic sequence 1, 1, 0, -1, -1, 0. -/
def per (n : ℕ) : ℤ :=
  if n % 6 = 0 then 1 else if n % 6 = 1 then 1 else if n % 6 = 2 then 0
  else if n % 6 = 3 then -1 else if n % 6 = 4 then -1 else 0

/-- The first row a(0, n) = n * A010892(n). -/
def a0 (n : ℕ) : ℤ := (n : ℤ) * per n

/-- The array a(m, n) of A110665. -/
def arr : ℕ → ℕ → ℤ
  | 0, n => a0 n
  | _ + 1, 0 => 0
  | m + 1, n + 1 => arr m (n + 1) + arr (m + 1) n

example : arr 0 0 = 0 ∧ arr 0 1 = 1 ∧ arr 0 2 = 0 ∧ arr 0 3 = -3 ∧ arr 0 4 = -4 := by
  simp [arr, a0, per]
example : arr 1 0 = 0 ∧ arr 1 1 = 1 ∧ arr 1 2 = 1 ∧ arr 1 3 = -2 ∧ arr 1 4 = -6 := by
  simp [arr, a0, per]
example : arr 2 0 = 0 ∧ arr 2 1 = 1 ∧ arr 2 2 = 2 ∧ arr 2 3 = 0 ∧ arr 2 4 = -6 := by
  simp [arr, a0, per]
example : arr 3 0 = 0 ∧ arr 3 1 = 1 ∧ arr 3 2 = 3 ∧ arr 3 3 = 3 ∧ arr 3 4 = -3 := by
  simp [arr, a0, per]
example : arr 4 0 = 0 ∧ arr 4 1 = 1 ∧ arr 4 2 = 4 ∧ arr 4 3 = 7 ∧ arr 4 4 = 4 := by
  simp [arr, a0, per]
example : arr 0 0 = 0 ∧ arr 1 1 = 1 ∧ arr 2 2 = 2 ∧ arr 3 3 = 3 ∧ arr 4 4 = 4 := by
  simp [arr, a0, per]

/-- The generating function of A110668, the third row of the array. -/
noncomputable def G : PowerSeries ℚ := PowerSeries.mk fun n => (arr 3 n : ℚ)

/-- Mathar's conjecture: G = x*(-1+2*x) / ((x^2-x+1)^2*(x-1)^3). -/
theorem main :
    G * (((PowerSeries.X : PowerSeries ℚ) ^ 2 - PowerSeries.X + 1) ^ 2 *
      (PowerSeries.X - 1) ^ 3) = PowerSeries.X * (2 * PowerSeries.X - 1) := by
  sorry

end OMA.S_oeis_a110668
