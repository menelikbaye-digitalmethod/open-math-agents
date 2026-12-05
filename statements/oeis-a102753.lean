import Mathlib

/-!
# Peter Bala's conjecture for Pi^2/2 (OEIS A102753)

Source: https://oeis.org/A102753

Credit: @max-otc

Claim: Pi^2/2 = Sum_{n = -oo..oo} (cos(Pi*sqrt(n^2+1)) - cos(Pi*n)), using the Eisenstein summation convention.
Convention fixed: the Eisenstein sum is the limit of the symmetric partial sums over n in [-N, N] as N → ∞, with n ranging over ℤ (the n = 0 term is included).
-/

namespace OMA.S_oeis_a102753

open Filter Real

/-- The summand cos(π √(n²+1)) - cos(π n) for an integer n. -/
noncomputable def term (n : ℤ) : ℝ :=
  Real.cos (Real.pi * Real.sqrt ((n : ℝ) ^ 2 + 1)) - Real.cos (Real.pi * (n : ℝ))

theorem main : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n)
    atTop (nhds (Real.pi ^ 2 / 2)) := by
  sorry

end OMA.S_oeis_a102753
