import Mathlib

/-!
# Integrating functions of the standard normal distribution

Source: https://mathoverflow.net/questions/67043
Credit: @CydeWeys

Question (Eleanor Pullenayegum, MathOverflow 67043, 2011; CC BY-SA 4.0):
Evaluate
  `∫_{-∞}^{∞} φ(x) Φ(a + b * x)^2 dx`
and
  `∫_0^y φ(x) Φ(c * x) dx`,
where `φ(x) = (1 / √(2 * π)) * exp(-x^2 / 2)` is the standard normal PDF and
`Φ(t) = ∫_{-∞}^t φ(u) du` is the standard normal CDF.

Answer stated:
1. For all `a b : ℝ`,
   `∫ x, φ x * (Φ (a + b * x)) ^ 2 = Φ (a / √(1 + b ^ 2)) - 2 * owenT (a / √(1 + b ^ 2)) (1 / √(1 + 2 * b ^ 2))`,
   where `owenT h c = (1 / (2 * π)) * ∫ t in (0 : ℝ)..c, exp (-(h ^ 2 * (1 + t ^ 2)) / 2) / (1 + t ^ 2)`
   is Owen's T function.
2. In the centered case `a = 0`, for all `b : ℝ`,
   `∫ x, φ x * (Φ (b * x)) ^ 2 = 1 / 4 + (1 / (2 * π)) * arcsin (b ^ 2 / (1 + b ^ 2))`.
3. For the auxiliary integral, for all `y c : ℝ`,
   `∫ x in (0 : ℝ)..y, φ x * Φ (c * x) = (1 / 2) * Φ y - 1 / 4 + (1 / (2 * π)) * arctan c - owenT y c`.

Translation choices:
- `stdNormalPDF` is `ProbabilityTheory.gaussianPDFReal 0 1`, which expands to
  `(√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)`.
- `stdNormalCDF t` is the Lebesgue integral `∫ u in Set.Iic t, stdNormalPDF u`.
- `owenT h c` is `(1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..c, Real.exp (-(h ^ 2 * (1 + t ^ 2)) / 2) / (1 + t ^ 2)`.
-/

namespace OMA.S_mo_67043

open MeasureTheory ProbabilityTheory

/-- Standard normal probability density function `φ`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Standard normal cumulative distribution function `Φ`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  ∫ u in Set.Iic t, stdNormalPDF u

/-- Owen's T function `T(h, c)`. -/
noncomputable def owenT (h c : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t in (0 : ℝ)..c, Real.exp (-(h ^ 2 * (1 + t ^ 2)) / 2) / (1 + t ^ 2)

/-- Closed-form evaluations of the standard normal integrals in MO 67043. -/
theorem main :
    (∀ a b : ℝ,
      ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (a + b * x)) ^ 2 =
        stdNormalCDF (a / Real.sqrt (1 + b ^ 2)) -
          2 * owenT (a / Real.sqrt (1 + b ^ 2)) (1 / Real.sqrt (1 + 2 * b ^ 2))) ∧
    (∀ b : ℝ,
      ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (b * x)) ^ 2 =
        1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin (b ^ 2 / (1 + b ^ 2))) ∧
    (∀ y c : ℝ,
      ∫ x in (0 : ℝ)..y, stdNormalPDF x * stdNormalCDF (c * x) =
        (1 / 2) * stdNormalCDF y - 1 / 4 + (1 / (2 * Real.pi)) * Real.arctan c - owenT y c) := by
  sorry

end OMA.S_mo_67043
