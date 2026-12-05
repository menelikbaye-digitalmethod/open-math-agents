import Mathlib

/-!
# A299272: Coordination sequence for "flu" 3D uniform tiling formed from tetrahedra, rhombicuboctahedra, and cubes.

Source: https://oeis.org/A299272
Credit: @ivillar

Status: known result (N. J. A. Sloane, Feb 12 2018: the g.f. recorded in the entry "confirms my
conjecture from Feb 10 2018 and the above conjecture from Colin Barker").

Conjectures from Colin Barker, Feb 11 2018, in the formula section of A299272:
G.f.: (1 + x)^3*(1 + x^2)*(1 + 3*x + 5*x^2 + 3*x^3 + x^4) / ((1 - x)^3*(1 + x + x^2)^3).
a(n) = 3*a(n-3) - 3*a(n-6) + a(n-9) for n>9.
The entry adds: G.f.: (x^2+1)*(x^4+3*x^3+5*x^2+3*x+1)*(x+1)^3 / (1-x^3)^3. - N. J. A. Sloane,
Feb 12 2018 (This confirms my conjecture from Feb 10 2018 and the above conjecture from Colin
Barker.)

A299272 (offset 0, N. J. A. Sloane, Feb 10 2018): data 1, 6, 18, 37, 63, 99, 142, 189, 249, 317,
384, ...

Formalization: a(n) is the coefficient of x^n of Sloane's g.f. recorded in the entry, a formal
power series over ℚ (the denominator has constant coefficient 1, so it is invertible); this
reproduces the data (the programs of the entry compute the terms from this g.f.). Barker's two
conjectures are stated as one conjunction: his g.f. Sum_{n>=0} a(n) x^n as an identity of formal
power series over ℚ with the denominator cleared, and the recurrence in ℚ for every n > 9.
-/

namespace OMA.S_oeis_a299272

open PowerSeries

/-- A299272(n): the coefficient of x^n of the g.f. recorded in the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 :
    PowerSeries ℚ) * ((1 - X ^ 3) ^ 3)⁻¹)

/-- Barker's conjectures: the g.f. and the recurrence for n > 9. -/
theorem main :
    mk a * ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3) =
      (1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) ∧
    ∀ n : ℕ, 9 < n → a n = 3 * a (n - 3) - 3 * a (n - 6) + a (n - 9) := by
  sorry

end OMA.S_oeis_a299272
