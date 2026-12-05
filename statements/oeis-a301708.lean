import Mathlib

/-!
# A301708: Coordination sequence for node of type V1 in "krc" 2-D tiling (or net).

Source: https://oeis.org/A301708
Credit: @ivillar

Status: false as stated (counterexample n = 0: a(0) = 1, but the right side is 0), kept as the
target of a disproof.

Conjecture (Colin Barker, Apr 07 2018), in the formula section of A301708:
a(n) = (i*((-i)^n - i^n) + 22*n) / 4 where i=sqrt(-1).

A301708 (offset 0, N. J. A. Sloane, Mar 26 2018): data 1, 6, 11, 16, 22, 28, 33, 38, 44, 50,
55, 60, 66, ...

Formula section of the entry: G.f. = (x^4+4*x^3+x^2+4*x+1)/((x^2+1)*(x-1)^2); the entry notes
that the linear recurrence and the g.f. are confirmed by the Shutov-Maleev link (Ray Chandler,
Aug 30 2023).

Formalization notes:
* a(n) is the coefficient of x^n of the g.f. of the entry, a formal power series over ℚ (the
  denominator has constant coefficient 1, so it is invertible). This reproduces the 56 terms of
  the data (n = 0..55).
* The closed form is stated in ℂ, with i = `Complex.I`, for every n ≥ 0: the conjecture gives no
  range and the offset is 0. On the data it holds for every n ≥ 1 and fails at n = 0, where the
  right side is (i*(1 - 1) + 0)/4 = 0 while a(0) = 1.
-/

namespace OMA.S_oeis_a301708

open PowerSeries

/-- A301708(n): the coefficient of x^n of (x^4+4x^3+x^2+4x+1)/((x^2+1)(x-1)^2). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 : PowerSeries ℚ) *
    ((X ^ 2 + 1) * (X - 1) ^ 2)⁻¹)

/-- Barker's closed form, as printed (no range given). -/
theorem main : ∀ n : ℕ,
    ((a n : ℚ) : ℂ) = (Complex.I * ((-Complex.I) ^ n - Complex.I ^ n) + 22 * (n : ℂ)) / 4 := by
  sorry

end OMA.S_oeis_a301708
