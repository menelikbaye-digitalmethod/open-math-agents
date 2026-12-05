import Mathlib

/-!
# A399321: Decimal expansion of Pi*(1 + gamma)/32.

Source: https://oeis.org/A399321
Credit: @journeyseeker29-dotcom

The entry defines this constant as Pi*(1 + gamma)/32, with gamma the
Euler-Mascheroni constant, and records a conjectural integral identity. The
comment writes the constant as A215722 - A019675 and compares it to I1 - I2,
where I1 is the Volchkov iterated integral of log |zeta| against the kernel
(1-12*t^2)/(1+4*t^2)^3 and I2 is the integral of 1 minus the sum of that
kernel over the nonnegative integers. Algebraically A215722 - A019675 equals
the negative of Pi*(1+gamma)/32, so the same identity is I1 - I2 = -(the
constant), or equivalently the constant equals I2 - I1. We state the latter,
which matches the sign of the named constant of this entry.
-/

namespace OMA.S_oeis_a399321

/-- The Volchkov kernel (1 - 12 t^2) / (1 + 4 t^2)^3. -/
noncomputable def kernel (t : ℝ) : ℝ :=
  (1 - 12 * t ^ 2) / (1 + 4 * t ^ 2) ^ 3

/-- Inner integral of log |zeta(s + i t)| along the half-line Re s >= 1/2. -/
noncomputable def logZetaIntegral (t : ℝ) : ℝ :=
  ∫ s in Set.Ici (1 / 2 : ℝ), Real.log ‖riemannZeta (s + t * Complex.I)‖

/-- The iterated Volchkov integral I1. -/
noncomputable def I1 : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), kernel t * logZetaIntegral t

/-- The single-variable integral I2 against the same kernel, summed over t = 0,1,2,... -/
noncomputable def I2 : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), 1 - ∑' t : ℕ, kernel (t * x)

/-- The conjectural identity recorded in the entry, with the sign that matches
`Pi*(1+gamma)/32` rather than `A215722 - A019675`. -/
theorem main :
    Real.pi * (1 + Real.eulerMascheroniConstant) / 32 = I2 - I1 := by
  sorry

end OMA.S_oeis_a399321
