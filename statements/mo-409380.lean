import Mathlib

/-!
# Does a holomorphic function with logarithmic growth at the boundary have L^2 boundary values?

Source: https://mathoverflow.net/questions/409380 (André Henriques, 25 Nov 2021).
Credit: @Andyi955

Let `f(z)` be a holomorphic function on the open unit disc `D = {z ∈ ℂ | |z| < 1}` with
logarithmic growth at the boundary, `|f(z)| = O(log (1 / (1 - |z|)))` as `|z| → 1⁻`.
The question asks whether the (distributional) boundary value of `f` lies in `L^2(S^1)`,
and explicitly gives the equivalent elementary formulation: do the functions
`g_ε : S^1 → ℂ` defined by `g_ε(z) := f((1 - ε) z)` form a Cauchy family in `L^2(S^1)`
as `ε → 0⁺`?

Conventions:
* Holomorphicity on the open unit disc is `DifferentiableOn ℂ f (Metric.ball 0 1)`.
* Logarithmic growth near the boundary `|z| → 1⁻` is formalized as the existence of
  `C > 0` and `r₀ ∈ (0, 1)` such that `‖f z‖ ≤ C * Real.log (1 / (1 - ‖z‖))` whenever
  `r₀ ≤ ‖z‖ < 1`.
* Parametrizing `S^1` by `θ ∈ [0, 2π] ↦ exp (i θ)`, for each `ε ∈ (0, 1)` the radial slice
  `θ ↦ f ((1 - ε) * exp (i θ))` is continuous on `[0, 2π]`, hence square-integrable.
  Being Cauchy in `L^2(S^1)` as `ε → 0⁺` means that for every `δ > 0` there is `η ∈ (0, 1)`
  such that the squared `L^2` distance `∫ θ in 0..2π, ‖g_{ε₁}(e^{iθ}) - g_{ε₂}(e^{iθ})‖^2`
  is less than `δ` for all `ε₁, ε₂ ∈ (0, η)`.
-/

namespace OMA.S_mo_409380

/-- For `ε ∈ (0, 1)`, `radialSlice f ε` is the function `g_ε(e^{iθ}) = f((1 - ε) e^{iθ})`
on the unit circle parametrized by angle `θ ∈ ℝ`. -/
noncomputable def radialSlice (f : ℂ → ℂ) (ε : ℝ) (θ : ℝ) : ℂ :=
  f (((1 - ε : ℝ) : ℂ) * Complex.exp (θ * Complex.I))

/-- MathOverflow #409380: Does every holomorphic function `f` on the open unit disc with
`|f(z)| = O(log (1 / (1 - |z|)))` near `|z| = 1` have the property that
`g_ε(z) = f((1 - ε) z)` is Cauchy in `L^2(S^1)` as `ε → 0⁺`? -/
theorem main :
    ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      (∃ C > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z ∈ Metric.ball (0 : ℂ) 1, r₀ ≤ ‖z‖ →
          ‖f z‖ ≤ C * Real.log (1 / (1 - ‖z‖))) →
      ∀ δ > 0, ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        ∀ ε₁ ∈ Set.Ioo (0 : ℝ) η, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) η,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖radialSlice f ε₁ θ - radialSlice f ε₂ θ‖ ^ 2 < δ := by
  sorry

end OMA.S_mo_409380
