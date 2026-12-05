import Mathlib

/-!
# A301710: Coordination sequence for node of type V2 in "krc" 2-D tiling (or net).

Source: https://oeis.org/A301710
Credit: @ivillar

Status: open conjecture (Colin Barker, Apr 07 2018). Here the closed form is derived from the
g.f. recorded in the entry, which is used as the definition (the entry notes that the linear
recurrence and the g.f. are confirmed by the Shutov-Maleev link, Ray Chandler, Aug 30 2023).

A301710 (offset 0, N. J. A. Sloane, Mar 26 2018): data 1, 5, 11, 17, 22, 27, 33, 39, 44, 49,
55, 61, 66, ...

Formula section of the entry:
G.f.: (x^4+3*x^3+3*x^2+3*x+1)/((x^2+1)*(x-1)^2); ...
a(n) = ((-i)^(1+n) + i^(1+n) + 22*n) / 4 for n>0, where i=sqrt(-1) (conjectured). - Colin
Barker, Apr 07 2018

Formalization: a(n) is the coefficient of x^n of the g.f. of the entry, a formal power series
over ℚ (the denominator has constant coefficient 1, so it is invertible). This reproduces all 57
terms of the data (n = 0..56). The closed form is stated in ℂ for every n > 0, with
i = `Complex.I`.
-/

namespace OMA.S_oeis_a301710

open PowerSeries

/-- A301710(n): the coefficient of x^n of (x^4+3x^3+3x^2+3x+1)/((x^2+1)(x-1)^2). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) *
    ((X ^ 2 + 1) * (X - 1) ^ 2)⁻¹)

/-- Barker's closed form for n > 0. -/
theorem main : ∀ n : ℕ, 0 < n →
    ((a n : ℚ) : ℂ) = ((-Complex.I) ^ (1 + n) + Complex.I ^ (1 + n) + 22 * (n : ℂ)) / 4 := by
  sorry

end OMA.S_oeis_a301710
