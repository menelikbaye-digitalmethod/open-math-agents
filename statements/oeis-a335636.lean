import Mathlib

/-!
# OEIS A335636: asymptotic conjecture

Source: https://oeis.org/A335636

Credit: @max-otc

Claim: a(n) ~ exp(-γ) * n * 2^(2n+2) * n! / π^(n+2), where a(n) is the n-th coefficient (times n!) of the e.g.f. Product_{k>0} 1/(1 - tan(x)^k / k).
Conventions: offset 0. The infinite product is truncated to k in 1..n, which gives the same coefficient of x^n because tan(x)^k has order k. tan = sin * cos⁻¹ as power series over ℚ. A080130 is exp(-γ), with γ = Real.eulerMascheroniConstant.
-/

namespace OMA.S_oeis_a335636

open PowerSeries

/-- The power series of tan over ℚ, as sin / cos. -/
noncomputable def tanSeries : PowerSeries ℚ := PowerSeries.sin ℚ * (PowerSeries.cos ℚ)⁻¹

/-- A335636: n! times the coefficient of x^n in the product over k = 1..n of 1/(1 - tan(x)^k/k). -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n
    (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℚ)⁻¹) • tanSeries ^ k)⁻¹)

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => ((a n : ℚ) : ℝ))
    (fun n : ℕ => Real.exp (-Real.eulerMascheroniConstant) * (n : ℝ) * 2 ^ (2 * n + 2)
      * (n.factorial : ℝ) / Real.pi ^ (n + 2)) := by
  sorry

end OMA.S_oeis_a335636
