import Mathlib

/-!
# A299273: Partial sums of A299272.

Source: https://oeis.org/A299273
Credit: @ivillar

Status: known result (N. J. A. Sloane, Feb 12 2018: "These conjectures are correct"), following
from the g.f. of A299272 that the entry of A299272 records as confirmed.

Conjectures from Colin Barker, Feb 11 2018, in the formula section of A299273:
G.f.: (1 + x)^3*(1 + x^2)*(1 + 3*x + 5*x^2 + 3*x^3 + x^4) / ((1 - x)^4*(1 + x + x^2)^3).
a(n) = a(n-1) + 3*a(n-3) - 3*a(n-4) - 3*a(n-6) + 3*a(n-7) + a(n-9) - a(n-10) for n>9.
The entry adds: These conjectures are correct. - N. J. A. Sloane, Feb 12 2018

A299273 (offset 0, N. J. A. Sloane, Feb 10 2018): data 1, 7, 25, 62, 125, 224, 366, 555, 804,
1121, 1505, ...
A299272 (offset 0): coordination sequence for "flu" 3D uniform tiling; its entry records
G.f.: (x^2+1)*(x^4+3*x^3+5*x^2+3*x+1)*(x+1)^3 / (1-x^3)^3. - N. J. A. Sloane, Feb 12 2018 (This
confirms my conjecture from Feb 10 2018 and the above conjecture from Colin Barker.)

Formalization: A299272(n) is the coefficient of x^n of its recorded g.f., a formal power series
over ℚ (the denominator has constant coefficient 1, so it is invertible), and
a(n) = A299272(0) + ... + A299272(n); this reproduces the data of A299273. The two conjectures are
stated as one conjunction: the g.f. Sum_{n>=0} a(n) x^n as an identity of formal power series
over ℚ with the denominator cleared, and the recurrence in ℚ for every n > 9.
-/

namespace OMA.S_oeis_a299273

open PowerSeries

/-- A299272(n): the coefficient of x^n of its g.f. -/
noncomputable def A299272 (n : ℕ) : ℚ :=
  coeff n (((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 :
    PowerSeries ℚ) * ((1 - X ^ 3) ^ 3)⁻¹)

/-- A299273(n): the partial sums of A299272. -/
noncomputable def a (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), A299272 k

/-- Barker's conjectures: the g.f. and the recurrence for n > 9. -/
theorem main :
    mk a * ((1 - X) ^ 4 * (1 + X + X ^ 2) ^ 3) =
      (1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) ∧
    ∀ n : ℕ, 9 < n → a n = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) - 3 * a (n - 6) +
      3 * a (n - 7) + a (n - 9) - a (n - 10) := by
  sorry

end OMA.S_oeis_a299273
