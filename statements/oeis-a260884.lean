import Mathlib

/-!
# OEIS A260884: set partitions of a 2n-set into even blocks, signed by parity of block count

Source: https://oeis.org/A260884

Credit: @max-otc

Claim: for n > 0, a(n) = 2 * exp(1) * Sum_{k>=1} k^(2n) * BesselI(k, -1).
Conventions: offset 0. a(n) = (2n)! [x^(2n)] exp(1 - cosh x), as given by the OEIS e.g.f.
The coefficient is computed in ℚ via exp(g) = Sum_j g^j / j!, where g = 1 - cosh x has zero constant term.
The result is an integer, so `Rat.num` recovers it exactly.
BesselI(k, x) = Sum_m (x/2)^(2m+k) / (m! (m+k)!), evaluated at x = -1.
-/

namespace OMA.S_oeis_a260884

open PowerSeries

/-- The power series 1 - cosh x over ℚ. -/
noncomputable def g : PowerSeries ℚ :=
  PowerSeries.mk fun j => if Even j ∧ j ≠ 0 then -(1 / (j.factorial : ℚ)) else 0

/-- A260884: (2n)! times the coefficient of x^(2n) in exp(g), as an integer. -/
noncomputable def a (n : ℕ) : ℤ :=
  (((2 * n).factorial : ℚ) *
    ∑ j ∈ Finset.range (2 * n + 1),
      (PowerSeries.coeff (2 * n) (g ^ j)) / (j.factorial : ℚ)).num

/-- Modified Bessel function I_k at x = -1, from its power series. -/
noncomputable def besselIneg1 (k : ℕ) : ℝ :=
  ∑' m : ℕ, ((-1 : ℝ) / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * ((m + k).factorial : ℝ))

theorem main : ∀ n : ℕ, 0 < n →
    ((a n : ℤ) : ℝ) =
      2 * Real.exp 1 * ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  sorry

end OMA.S_oeis_a260884
