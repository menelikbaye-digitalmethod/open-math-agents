import Mathlib

/-!
# OEIS A335638: e.g.f. Product_{k>0} (1 + tan(x)^k / k)

Source: https://oeis.org/A335638

Credit: @max-otc

Claim: a(n) ~ exp(-gamma) * 2^(2n+1) * n! / Pi^(n+1) as n tends to infinity, where exp(-gamma) is A080130.
Conventions: offset 0. a(n) = n! * [x^n] of the product over k in 1..n of (1 + tan(x)^k / k), computed over ℚ.
Factors with k > n are 1 modulo x^(n+1), so truncating the product at k = n is exact.
-/

namespace OMA.S_oeis_a335638

/-- The power series of tan(x) over ℚ, as sin * cos⁻¹. -/
noncomputable def tanS : PowerSeries ℚ := PowerSeries.sin ℚ * (PowerSeries.cos ℚ)⁻¹

/-- A335638(n) = n! times the coefficient of x^n in prod_{k=1}^n (1 + tan(x)^k / k). -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, (1 + PowerSeries.C (1 / (k : ℚ)) * tanS ^ k))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((a n : ℚ) : ℝ))
      (fun n : ℕ => Real.exp (-Real.eulerMascheroniConstant) * 2 ^ (2 * n + 1)
        * (n.factorial : ℝ) / Real.pi ^ (n + 1)) := by
  sorry

end OMA.S_oeis_a335638
