import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# OEIS A115362: Dirichlet generating function

Source: https://oeis.org/A115362
Conjecture: Ralf Stephan, March 27, 2015.

The sequence starts at zero. Its published Lambert series assigns to degree
`n > 0` the number of powers of four dividing `n`, so the Dirichlet series
uses OEIS term `n - 1` at denominator `n ^ s`.
-/

namespace OMA.S_oeis_a115362

open scoped BigOperators

noncomputable def powerOfFour (n : ℕ) : ℂ := by
  classical
  exact if n ∈ Set.range (fun k : ℕ => 4 ^ k) then 1 else 0

noncomputable def coefficients (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, powerOfFour d

theorem main : ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum coefficients s (riemannZeta s / (1 - (2 : ℂ) ^ (-2 * s))) := by
  sorry

end OMA.S_oeis_a115362
