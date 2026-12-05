import Mathlib

/-!
# OEIS A054391: continued fraction and Motzkin-substitution g.f. conjectures

Source: https://oeis.org/A054391
Credit: Sudharsan Rajendiran

A054391 counts permutations with certain forbidden subsequences; Mansour and Shattuck give the
g.f. `A(x) = 1 - 2x^2/(2x^2 - 3x + 1 - sqrt(1 - 2x - 3x^2))`, which we use as the definition.
Two conjectured g.f. forms are stated in the entry:
* Paul Barry (Jan 2009): `A(x) = 1/(1-x-x^2/(1-2x-x^2/(1-x-x^2/(1-x-x^2/(1-x-...)))))`, a
  continued fraction whose second level is `1-2x` and all further levels are `1-x`;
* R. J. Mathar (Jul 2009): the inverse Motzkin transform apparently yields 1 followed by A000930,
  implying `A(x) = 1 + z/(1 - z - z^3)` with `z = x M(x)`, `M` the Motzkin g.f. A001006.

Formalization conventions: all series are in `ℚ⟦X⟧`. `Sq` is the square root of
`1 - 2x - 3x^2` with constant term 1, and `A` is characterized by `A * D = D - 2x^2` with
`D = 2x^2 - 3x + 1 - Sq` (`D` is nonzero, so `A` is unique). The tail of Barry's continued
fraction, all of whose levels are `1-x`, is the series `M` with `M (1 - x - x^2 M) = 1`, which is
the Motzkin g.f. (unique power-series solution); this same `M` is used in Mathar's form. The
continued fraction is then `1/(1 - x - x^2 B)` with `B (1 - 2x - x^2 M) = 1`. Both identities
were checked against the data to 16 terms.
-/

namespace OMA.S_oeis_a054391

open PowerSeries

/-- The denominator `2x^2 - 3x + 1 - Sq` of the Mansour-Shattuck g.f. -/
noncomputable def D (Sq : PowerSeries ℚ) : PowerSeries ℚ := 2 * X ^ 2 - 3 * X + 1 - Sq

/-- Barry's continued fraction and Mathar's Motzkin-substitution form of the g.f. of A054391. -/
theorem main : ∀ Sq A M B : PowerSeries ℚ,
    constantCoeff Sq = 1 → Sq ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    A * D Sq = D Sq - 2 * X ^ 2 →
    M * (1 - X - X ^ 2 * M) = 1 →
    B * (1 - 2 * X - X ^ 2 * M) = 1 →
    A * (1 - X - X ^ 2 * B) = 1 ∧
    A * (1 - X * M - (X * M) ^ 3) = 1 - X * M - (X * M) ^ 3 + X * M := by
  sorry

end OMA.S_oeis_a054391
