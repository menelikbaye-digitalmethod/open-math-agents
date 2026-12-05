import Mathlib

/-!
# OEIS A138350: e.g.f. conjecture for the moments of tr(A^2) in USp(4)

Source: https://oeis.org/A138350
Credit: @max-otc

Claim: the sequence a(n), defined by the integral formula in the OEIS entry, has e.g.f. BesselI[1,2x](BesselI[0,2x]-BesselI[1,2x])/x.
Conventions: offset 0, a(n) = (1/2)∫_0^π∫_0^π (2cos2x+2cos2y)^n (2cosx-2cosy)^2 (2/π sin²x)(2/π sin²y) dx dy.
The Bessel functions I_0 and I_1 are defined by their power series. The identity is stated as a HasSum for every real x ≠ 0, since the division by x is only meaningful there.
-/

namespace OMA.S_oeis_a138350

open Real

/-- Modified Bessel function I_0(z) = ∑ (z/2)^(2k) / (k!)^2. -/
noncomputable def I0 (z : ℝ) : ℝ :=
  ∑' k : ℕ, (z / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)

/-- Modified Bessel function I_1(z) = ∑ (z/2)^(2k+1) / (k! (k+1)!). -/
noncomputable def I1 (z : ℝ) : ℝ :=
  ∑' k : ℕ, (z / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- The OEIS integral formula for a(n). -/
noncomputable def a (n : ℕ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
    (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)) ^ n
      * (2 * Real.cos x - 2 * Real.cos y) ^ 2
      * (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)

theorem main : ∀ x : ℝ, x ≠ 0 →
    HasSum (fun n : ℕ => a n * x ^ n / (n.factorial : ℝ))
      (I1 (2 * x) * (I0 (2 * x) - I1 (2 * x)) / x) := by
  sorry

end OMA.S_oeis_a138350
