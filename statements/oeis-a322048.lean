import Mathlib

/-!
# A322048: Final elements in rows when A322050 is displayed as a triangle.

Source: https://oeis.org/A322048
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 5, 15, 35, 81, 173, 357, 725, 1461, 2933, 5877, 11765, 23541, ...
The entry records the conjectures
  Conjectures: a(n) = 2*a(n-1) + 11 for n >= 5; G.f. = x*(6*x^4+2*x^2+2*x+1)/((1-x)*(1-2*x)).

Reading: the sequence is taken to be the one given by the first four terms of the DATA section and
the conjectured recurrence a(n) = 2*a(n-1) + 11 for n >= 5 (with a(0) = 0 below the offset), and
the theorem states that the conjectured generating function is the generating function of this
sequence. The identity is stated after multiplying by the denominator (1-x)*(1-2*x).

Numerical check (Python): the recurrence with the four initial terms reproduces all 16 terms of
the DATA section, and the expansion of the generating function agrees with it for the first 200
coefficients.
-/

namespace OMA.S_oeis_a322048

open PowerSeries

/-- A322048: `a(1..4) = 1, 5, 15, 35` and the conjectured recurrence `a(n) = 2 a(n-1) + 11` for
`n ≥ 5`; `a(0) = 0` (below the offset). -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 15
  | 4 => 35
  | n + 5 => 2 * a (n + 4) + 11

/-- The conjectured generating function `x*(6*x^4+2*x^2+2*x+1)/((1-x)*(1-2*x))`. -/
theorem main :
    PowerSeries.mk a * ((1 - X) * (1 - 2 * X)) =
      (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a322048
