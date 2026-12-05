import Mathlib

/-!
# OEIS A098926: permanent of a (0,1)-matrix with zeros along a 3-right-3-down staircase path

Source: https://oeis.org/A098926
Credit: Sudharsan Rajendiran

A098926(n) (offset 0) is the permanent of the `n × n` (0,1)-matrix whose `(i,j)` entry is zero iff
it is on the path which starts at the entry `(1,1)` and moves alternately 3 steps (entries) to the
right and 3 steps down: the zero entries are `(1,1), (1,2), (1,3), (2,3), (3,3), (3,4), (3,5),
(4,5), (5,5), ...`. With 0-based indices this means: in an even row `i` the zeros are in columns
`i, i+1, i+2`, and in an odd row `i` the only zero is in column `i+1`. (This reproduces the data.)

Manuel Kauers and Christoph Koutschan conjectured (Mar 02 2023) a recurrence of order 8 and degree 7
and a third-order differential equation for the generating function; both are stated here as a
conjunction. The differential equation holds for the series `Sum_{n≥1} a(n) x^n`, i.e. the g.f.
with the constant term `a(0) = 1` removed (with the constant term included the left side equals
the polynomial multiplying `f`, as we checked numerically), so we state it for that series.

Conventions: the recurrence is stated over `ℤ` for all `n ≥ 0`; the differential equation is an
identity in `ℚ⟦X⟧`, with `derivative ℚ` the formal derivative.
-/

namespace OMA.S_oeis_a098926

/-- The `n × n` (0,1)-matrix with zeros on the staircase path (0-based indices). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    if (Even i.val ∧ i.val ≤ j.val ∧ j.val ≤ i.val + 2) ∨ (Odd i.val ∧ j.val = i.val + 1) then 0
    else 1

/-- A098926(n): the permanent of `M n`. -/
def a (n : ℕ) : ℕ := (M n).permanent

open PowerSeries in
/-- Coefficient of the third derivative of `f` in the differential equation. -/
noncomputable def P3 : PowerSeries ℚ :=
  X ^ 5 * (X ^ 2 - 1) ^ 3 * (X ^ 8 - 2 * X ^ 7 - 12 * X ^ 6 + 28 * X ^ 5 - 10 * X ^ 4
    - 22 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1)

open PowerSeries in
/-- Coefficient of the second derivative of `f` in the differential equation. -/
noncomputable def P2 : PowerSeries ℚ :=
  X ^ 4 * (X ^ 2 - 1) * (5 * X ^ 12 - 12 * X ^ 11 - 76 * X ^ 10 + 212 * X ^ 9 - 143 * X ^ 8
    - 156 * X ^ 7 + 80 * X ^ 6 + 36 * X ^ 5 + 7 * X ^ 4 - 24 * X ^ 3 - 4 * X ^ 2 + 8 * X + 3)

open PowerSeries in
/-- Coefficient of the first derivative of `f` in the differential equation. -/
noncomputable def P1 : PowerSeries ℚ :=
  X * (X ^ 2 - 1) * (4 * X ^ 14 - 9 * X ^ 13 - 95 * X ^ 12 + 342 * X ^ 11 - 288 * X ^ 10
    - 29 * X ^ 9 - 75 * X ^ 8 - 336 * X ^ 7 + 252 * X ^ 6 + 121 * X ^ 5 - 53 * X ^ 4
    + 10 * X ^ 3 - 3 * X - 1)

open PowerSeries in
/-- Coefficient of `f` in the differential equation. -/
noncomputable def P0 : PowerSeries ℚ :=
  2 * (2 * X ^ 14 - 13 * X ^ 13 + 12 * X ^ 12 - 128 * X ^ 11 + 40 * X ^ 10 + 513 * X ^ 9
    - 410 * X ^ 8 - 24 * X ^ 7 + 218 * X ^ 6 - 283 * X ^ 5 + 16 * X ^ 4 + 104 * X ^ 3
    - 4 * X ^ 2 - 9 * X - 2)

/-- The g.f. without its constant term: `Sum_{n>=1} a(n) x^n`. -/
noncomputable def f : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)

open PowerSeries in
theorem main :
    (∀ n : ℕ,
      (3 * (n : ℤ) ^ 5 + 80 * n ^ 4 + 763 * n ^ 3 + 3184 * n ^ 2 + 5915 * n + 4080) * a (n + 8)
      + (-3 * (n : ℤ) ^ 5 - 83 * n ^ 4 - 833 * n ^ 3 - 3663 * n ^ 2 - 6967 * n - 4465) * a (n + 7)
      + (-3 * (n : ℤ) ^ 7 - 122 * n ^ 6 - 2039 * n ^ 5 - 18038 * n ^ 4 - 90333 * n ^ 3
          - 252920 * n ^ 2 - 364438 * n - 211080) * a (n + 6)
      + (17 * (n : ℤ) ^ 5 + 445 * n ^ 4 + 4253 * n ^ 3 + 17161 * n ^ 2 + 24893 * n + 1765) * a (n + 5)
      + (9 * (n : ℤ) ^ 7 + 318 * n ^ 6 + 4409 * n ^ 5 + 30672 * n ^ 4 + 113879 * n ^ 3
          + 219268 * n ^ 2 + 186788 * n + 35600) * a (n + 4)
      + (-(n : ℤ) ^ 5 + 103 * n ^ 4 + 2125 * n ^ 3 + 14395 * n ^ 2 + 38283 * n + 32845) * a (n + 3)
      + (-9 * (n : ℤ) ^ 7 - 294 * n ^ 6 - 3677 * n ^ 5 - 22722 * n ^ 4 - 76591 * n ^ 3
          - 146304 * n ^ 2 - 157554 * n - 81720) * a (n + 2)
      - ((n : ℤ) + 1) * (13 * n ^ 4 + 388 * n ^ 3 + 3717 * n ^ 2 + 13424 * n + 16865) * a (n + 1)
      + (n : ℤ) * (n + 1) * (3 * n ^ 5 + 95 * n ^ 4 + 1113 * n ^ 3 + 5983 * n ^ 2 + 14907 * n
          + 14025) * a n = 0) ∧
    (P3 * derivative ℚ (derivative ℚ (derivative ℚ f)) + P2 * derivative ℚ (derivative ℚ f)
      + P1 * derivative ℚ f + P0 * f = 0) := by
  sorry

end OMA.S_oeis_a098926
