import Mathlib

/-!
# OEIS A337993: numbers k with L(k) < sigma(k) + k/Pi^2

Source: https://oeis.org/A337993
Credit: @max-otc

Claim (site conjecture): the set of k ≥ 1 with L(k) < sigma(k) + k/Pi^2 is finite,
where H(k) = sum_{j=1..k} 1/j and L(k) = floor(H(k) + exp(H(k)) * log(H(k))).
Conventions: offset 1, so k ranges over positive integers; sigma is the sum of divisors (sigma 1).
-/

namespace OMA.S_oeis_a337993

/-- The harmonic number H(k) = sum_{j=1..k} 1/j as a real number. -/
noncomputable def H (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ)

/-- L(k) = floor(H(k) + exp(H(k)) * log(H(k))). -/
noncomputable def L (k : ℕ) : ℤ := ⌊H k + Real.exp (H k) * Real.log (H k)⌋

/-- The conjecture: the set of terms of A337993 is finite. -/
theorem main : {k : ℕ | 1 ≤ k ∧
    (L k : ℝ) < (ArithmeticFunction.sigma 1 k : ℝ) + (k : ℝ) / Real.pi ^ 2}.Finite := by
  sorry

end OMA.S_oeis_a337993
