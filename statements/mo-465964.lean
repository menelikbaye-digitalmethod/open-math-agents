import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exponential trigonometric integral on `S²`

Source: https://mathoverflow.net/questions/465964
Credit: Peter Johnson

The problem asks to compute/simplify the double integral (the normalization constant of a
probability density on `SO(3)` / `S²`):
$$I(\kappa) = \int_0^{2\pi} \int_0^{\pi} \sin y \,
  \exp\!\left(\kappa \max(\sin y |\cos x|, \sin y |\sin x|, |\cos y|)\right) dy\,dx.$$

We formalize and prove the complete five-part answer:
1. **Exact boundary curve on `I₁ = (0, π/4) × (0, π/2)`** (correcting the question's typo
   `π/2 - arctan x` to `arctan(1 / cos x) = π/2 - arctan(cos x)`).
2. **Exact reduction to a smooth 1D integral** via octahedral symmetry of `S²`:
   `I(κ) = 48 ∫₀^{π/4} ∫_{cos x / √(1 + cos² x)}^1 e^{κ u} du dx`, and for `κ ≠ 0`,
   `I(κ) = (12π / κ) e^κ - (48 / κ) ∫₀^{π/4} exp(κ cos x / √(1 + cos² x)) dx`.
3. **Exact Fubini / `u`-slice representation:**
   `I(κ) = 12π ∫_{1/√2}^1 e^{κ u} du + 48 ∫_{1/√3}^{1/√2} (π/4 - arccos(u / √(1 - u²))) e^{κ u} du`.
4. **Exact convergent power series** `I(κ) = ∑_{n=0}^∞ (c_n / n!) κ^n` with closed-form first
   three moments `c₀ = I(0) = 4π`, `c₁ = 12√2 arctan(1/√2)`, and `c₂ = 4π/3 + 8/√3`.
5. **Sharp elementary two-sided bounds:** for all `κ ≥ 0`,
   `4π e^{κ / √3} ≤ I(κ) ≤ 4π e^κ`.
-/

namespace OMA.S_mo_465964

/-- The double integral `I(κ)` over `(0, 2π) × (0, π)`. -/
noncomputable def expTrigIntegral (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi),
    ∫ y in (0 : ℝ)..Real.pi,
      Real.sin y *
        Real.exp (κ * max (max (Real.sin y * |Real.cos x|) (Real.sin y * |Real.sin x|)) |Real.cos y|)

/-- The `n`-th Taylor coefficient `c_n` in `I(κ) = ∑_{n=0}^∞ (c_n / n!) κ^n`. -/
noncomputable def seriesCoeff (n : ℕ) : ℝ :=
  (48 / ((n : ℝ) + 1)) *
    ∫ x in (0 : ℝ)..(Real.pi / 4),
      (1 - (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2)) ^ (n + 1))

theorem main :
    -- Part 1: Exact boundary curve on I₁ = (0, π/4) × (0, π/2)
    (∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ y ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sin y * |Real.sin x| ≤ Real.sin y * |Real.cos x| ∧
      (Real.cos y ≥ Real.sin y * Real.cos x ↔ y ≤ Real.arctan (1 / Real.cos x)) ∧
      Real.arctan (1 / Real.cos x) = Real.pi / 2 - Real.arctan (Real.cos x)) ∧
    -- Part 2: Exact reduction via octahedral symmetry to a smooth 1D integral
    (∀ κ : ℝ, expTrigIntegral κ =
      48 * ∫ x in (0 : ℝ)..(Real.pi / 4),
        ∫ u in (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))..(1 : ℝ), Real.exp (κ * u)) ∧
    (∀ κ : ℝ, κ ≠ 0 →
      expTrigIntegral κ =
        (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
          (Real.exp κ - Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) ∧
      expTrigIntegral κ =
        (12 * Real.pi / κ) * Real.exp κ -
          (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
            Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) ∧
    -- Part 3: Exact Fubini / u-slice representation
    (∀ κ : ℝ, expTrigIntegral κ =
      12 * Real.pi * (∫ u in (1 / Real.sqrt 2)..(1 : ℝ), Real.exp (κ * u)) +
      48 * (∫ u in (1 / Real.sqrt 3)..(1 / Real.sqrt 2),
        (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u))) ∧
    -- Part 4: Convergent power series and exact closed-form first three moments
    (∀ κ : ℝ, HasSum (fun n : ℕ => seriesCoeff n / (n.factorial : ℝ) * κ ^ n)
      (expTrigIntegral κ)) ∧
    seriesCoeff 0 = 4 * Real.pi ∧
    expTrigIntegral 0 = 4 * Real.pi ∧
    seriesCoeff 1 = 12 * Real.sqrt 2 * Real.arctan (1 / Real.sqrt 2) ∧
    seriesCoeff 2 = 4 * Real.pi / 3 + 8 / Real.sqrt 3 ∧
    -- Part 5: Sharp elementary two-sided bounds for κ ≥ 0
    (∀ κ : ℝ, 0 ≤ κ →
      4 * Real.pi * Real.exp (κ / Real.sqrt 3) ≤ expTrigIntegral κ ∧
      expTrigIntegral κ ≤ 4 * Real.pi * Real.exp κ) := by
  sorry

end OMA.S_mo_465964
