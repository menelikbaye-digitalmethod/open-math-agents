import Mathlib

/-!
# OEIS A348197: composition of the g.f. of A086246 with itself

Source: https://oeis.org/A348197
Credit: Sudharsan Rajendiran

A348197 is the composition `F(F(x))` of the g.f. `F(x) = (1 + x - sqrt(1 - 2x - 3x^2))/2` of
A086246 with itself (offset 0). The entry notes that `a(n) = A068875(n-1)` for `1 <= n <= 7` and
conjectures that `a(n) > A068875(n-1)` for `n > 7`, equivalently `a(n) > 2 A000108(n-1)` for
`n > 7` (A000108 = Catalan numbers). We state the second form.

Conventions: the coefficients of `F` are `0, 1` and then the Motzkin numbers:
`[x^n] F = M(n-2)` for `n >= 2`, where `M k = Sum_j C(k,2j) Catalan(j)` (A001006); indeed
A086246 = 0, 1, 1, 1, 2, 4, 9, 21, ... and `F = x + x^2 M(x)` with `M = 1 + x M + x^2 M^2`.
The composition is `PowerSeries.subst F F` (`F` has zero constant term), over `ℚ`.
-/

namespace OMA.S_oeis_a348197

/-- The Motzkin number A001006(k). -/
def motzkin (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k / 2 + 1), k.choose (2 * j) * catalan j

/-- The g.f. of A086246: `x + Sum_{n >= 2} M(n-2) x^n`. -/
noncomputable def F : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else if n = 1 then 1 else (motzkin (n - 2) : ℚ)

/-- A348197(n) = `[x^n] F(F(x))`. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff n (PowerSeries.subst F F)

theorem main : ∀ n : ℕ, 7 < n → 2 * (catalan (n - 1) : ℚ) < a n := by
  sorry

end OMA.S_oeis_a348197
