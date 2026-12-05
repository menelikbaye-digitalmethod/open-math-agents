import Mathlib

/-!
# A227375: G.f.: 1/(1 - x*(1-x^6)/(1 - x^2*(1-x^7)/(1 - x^3*(1-x^8)/(1 - x^4*(1-x^9)/(1 -
x^5*(1-x^10)/(1 - ...)))))), a continued fraction.

Source: https://oeis.org/A227375
Credit: @Squee451

Data (offset 0): 1, 1, 1, 2, 3, 5, 9, 14, 24, 41, 69, 118, 200, 340, 579, 985, 1677, 2854, ...

Conjecture (R. J. Mathar, Jul 17 2013, in the entry's formula section): G.f.
-(x^4+x-1)*(x^5+x^4+x^3-x-1) / ( (x-1)*(x^4+x^3+x^2+x+1)*(x^7+x^6+x^5-x^3-x^2-x+1) ).

Conventions.
* Everything is a formal power series over ℚ. `cf d k` is the continued fraction cut off after
  `d` levels, starting at the level with numerator `x^k*(1-x^(k+5))`:
  `cf 0 k = 1` and `cf (d+1) k = 1 / (1 - x^k*(1-x^(k+5)) * cf d (k+1))`.
  The series being inverted have constant coefficient 1.
* The infinite continued fraction of the title is the coefficientwise limit of the cut-off
  fractions `cf d 1`: a level `k` only affects coefficients of degree at least `k`. The statement
  says that the limit is the conjectured rational function: the coefficient of `x^n` in `cf (d+1) 1`
  equals that of the rational function whenever `d ≥ n`. (For example `cf 2 1 = 1 + x + x^2 +
  2x^3 + 3x^4 + 5x^5 + 8x^6 + ...`, already correct through `x^5`.)
* The denominator has constant coefficient -1, so the rational function is a power series.
-/

namespace OMA.S_oeis_a227375

open PowerSeries

/-- The continued fraction cut off after `d` levels, starting at level `k`. -/
noncomputable def cf : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | d + 1, k => (1 - X ^ k * (1 - X ^ (k + 5)) * cf d (k + 1))⁻¹

/-- The conjectured generating function. -/
noncomputable def conjectured : PowerSeries ℚ :=
  -((X ^ 4 + X - 1) * (X ^ 5 + X ^ 4 + X ^ 3 - X - 1)) *
    ((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 7 + X ^ 6 + X ^ 5 - X ^ 3 - X ^ 2 - X + 1))⁻¹

theorem main : ∀ n d : ℕ, n ≤ d → coeff n (cf (d + 1) 1) = coeff n conjectured := by
  sorry

end OMA.S_oeis_a227375
