import Mathlib

/-!
# Weighted Poincaré inequality

Source: https://mathoverflow.net/questions/54557

Given a probability distribution `π` on `ℝ` with density `e^{-H(x)}` and a positive function
`h : ℝ → (0, ∞)`, a weight function `w : ℝ → ℝ` satisfies the weighted Poincaré inequality if
for every smooth function `φ` with `∫ φ dπ = 0`,
`∫ (φ'(x))² w(x)² dπ(x) ≥ ∫ φ(x)² dπ(x)`.

The question asks to compute the optimal weight `w` minimizing `∫ w(x)² h(x)² dπ(x)`.

Answer: let `Φ(x) = ∫₀ˣ h(t) dt - ∫ (∫₀ʸ h(t) dt) dπ(y)` be the centered antiderivative of `h`
(so `Φ' = h` and `∫ Φ dπ = 0`). The optimal weight is given explicitly by the generalized Stein
kernel formula
`w₀(x) = √((∫_{x}^{∞} Φ(t) e^{-H(t)} dt) / (h(x) e^{-H(x)}))`,
which is everywhere strictly positive, satisfies the weighted Poincaré inequality for `π`,
attains `∫ w₀² h² dπ = ∫ Φ² dπ = Var_π(Φ)`, and minimizes `∫ w² h² dπ` among all weights `w`
satisfying the weighted Poincaré inequality (for the standard Gaussian with `h = 1`, this gives
`Φ(x) = x` and the constant optimal weight `w₀(x) = 1`).

Modelling choices:
* The probability measure `π` with density `e^{-H(x)}` is `volume.withDensity` of
  `ENNReal.ofReal (Real.exp (-H x))`, with `Continuous H` and total mass `1`.
* `h` is smooth (`ContDiff ℝ ∞ h`), everywhere positive, with `π`-integrable antiderivative
  `x ↦ ∫ t in 0..x, h t` (so that the centered antiderivative `Φ` is well-defined).
* Nonnegative squared integrals in the Poincaré inequality and objective are formulated using
  `lintegral` (`∫⁻ ... ENNReal.ofReal ...`) in `ℝ≥0∞`, avoiding the Bochner convention that
  assigns `0` to non-integrable functions.
* In `HasWeightedPoincare`, smooth test functions `φ` (`ContDiff ℝ ∞ φ`) are required to be
  `π`-integrable with mean `0`, capturing `∫ φ dπ = 0` without Bochner default values.
-/

namespace OMA.S_mo_54557

open MeasureTheory
open scoped ContDiff

/-- The measure on `ℝ` with Lebesgue density `x ↦ exp (-H x)`. -/
noncomputable def probMeasure (H : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-H x))

/-- `w` satisfies the weighted Poincaré inequality for `π`: for every smooth `π`-integrable
function `φ` with zero mean, `∫⁻ φ² dπ ≤ ∫⁻ (φ')² w² dπ`. -/
def HasWeightedPoincare (π : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → Integrable φ π → (∫ x, φ x ∂π = 0) →
    ∫⁻ x, ENNReal.ofReal ((φ x) ^ 2) ∂π ≤
      ∫⁻ x, ENNReal.ofReal ((deriv φ x) ^ 2 * (w x) ^ 2) ∂π

/-- The centered antiderivative `Φ(x) = ∫₀ˣ h(t) dt - E_π[∫₀ˣ h(t) dt]` of `h`. -/
noncomputable def centeredAntideriv (H h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, h t) - ∫ y, (∫ t in (0 : ℝ)..y, h t) ∂(probMeasure H)

/-- The explicit optimal weight `w₀(x) = √((∫_{x}^{∞} Φ(t) e^{-H(t)} dt) / (h(x) e^{-H(x)}))`. -/
noncomputable def optimalWeight (H h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt
    ((∫ t in Set.Ioi x, centeredAntideriv H h t * Real.exp (-H t)) / (h x * Real.exp (-H x)))

/-- For any continuous `H` giving a probability density `e^{-H}` on `ℝ` and any smooth positive
`h` with `π`-integrable antiderivative, `optimalWeight H h` is strictly positive everywhere,
satisfies the weighted Poincaré inequality for `π`, attains weighted cost equal to `Var_π(Φ)`,
and minimizes `∫⁻ w² h² dπ` among all weights `w` satisfying the weighted Poincaré inequality. -/
theorem main :
    ∀ (H h : ℝ → ℝ),
      Continuous H →
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-H x)) = 1) →
      ContDiff ℝ ∞ h →
      (∀ x : ℝ, 0 < h x) →
      Integrable (fun x : ℝ => ∫ t in (0 : ℝ)..x, h t) (probMeasure H) →
      (∀ x : ℝ, 0 < optimalWeight H h x) ∧
      HasWeightedPoincare (probMeasure H) (optimalWeight H h) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal ((optimalWeight H h x) ^ 2 * (h x) ^ 2) ∂(probMeasure H) =
        ∫⁻ x : ℝ, ENNReal.ofReal ((centeredAntideriv H h x) ^ 2) ∂(probMeasure H)) ∧
      (∀ w : ℝ → ℝ, HasWeightedPoincare (probMeasure H) w →
        ∫⁻ x : ℝ, ENNReal.ofReal ((optimalWeight H h x) ^ 2 * (h x) ^ 2) ∂(probMeasure H) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal ((w x) ^ 2 * (h x) ^ 2) ∂(probMeasure H)) := by
  sorry

end OMA.S_mo_54557
