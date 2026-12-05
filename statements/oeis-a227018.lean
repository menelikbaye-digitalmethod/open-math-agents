import Mathlib

/-!
# The quartic harmonic means of OEIS A227018

The arguments of the mean form the interval from g(n-1)+1 through g(n),
where g(n) = binomial(n+3,4). The generating function in the entry places
the first listed term at exponent zero. Clark Kimberling, https://oeis.org/A227018.
-/
namespace OMA.S_oeis_a227018
open Finset

def g (n : ℕ) := (n+3).choose 4

noncomputable def term (n : ℕ) : ℤ :=
  let N := g (n+1) - g n
  ⌊(N:ℝ) / ∑ j ∈ range N, (1 / ((g n:ℝ)+1+j))⌋

/-- Coefficients of Kimberling's numerator in ascending order. -/
def numerator : List ℤ := [-1, 1, -3, -2, 2, -2, -3, 0, 2, -5, 0, 0, -1, -1, -4, 4, -4, -2, 2, -2, -4, 4, -4, -1, -1, 1, -4, 1, -1, -3, 3, -5, 0, 0, -1, -2, 1, -3, 2, 2, -2, -3, 6, -3, -3, 6, -4, 1]

noncomputable def denominator (x : PowerSeries ℤ) : PowerSeries ℤ :=
  (-1+x)^5*(1+x)*(1+x^2)*(1-x+x^2)*(1+x+x^2)*(1-x^2+x^4)*
  (1-x^3+x^6)*(1+x^3+x^6)*(1-x^6+x^12)

theorem main : denominator PowerSeries.X * PowerSeries.mk term =
    PowerSeries.mk (fun n => numerator[n]?.getD 0) := by sorry

end OMA.S_oeis_a227018
