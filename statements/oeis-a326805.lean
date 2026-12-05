import Mathlib

/-!
# OEIS A326805: floor of the sum of n^sqrt(k) / Gamma(sqrt(k)+1)

Source: https://oeis.org/A326805
Credit: @max-otc

Claim (Kotesovec's conjecture): a(n) ~ 2*n*exp(n) as n tends to infinity, where
a(n) = floor( Sum_{k>=0} n^sqrt(k) / Gamma(sqrt(k)+1) ).
Conventions: offset 0, real power via Real.rpow, the series is a real tsum (it converges for every n).
-/

namespace OMA.S_oeis_a326805

/-- a(n) = floor( sum over k >= 0 of n^sqrt(k) / Gamma(sqrt(k) + 1) ). -/
noncomputable def a (n : ℕ) : ℕ :=
  ⌊∑' k : ℕ, (n : ℝ) ^ (Real.sqrt (k : ℝ)) / Real.Gamma (Real.sqrt (k : ℝ) + 1)⌋₊

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 2 * (n : ℝ) * Real.exp (n : ℝ)) := by
  sorry

end OMA.S_oeis_a326805
