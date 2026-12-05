import Mathlib

/-!
# Fokker-Planck equation for a truncated (absorbed) arithmetic Brownian motion

Source: https://mathoverflow.net/questions/285378
-- Credit: @max-otc

Let `X_t = x + b t + σ W_t` with `σ > 0`, `W` a standard Brownian motion and `x` a random
variable independent of `W` with density `m₀`. Let `T = inf {t > 0 : X_t ∉ (0,1)}` and
`Y_t = X_{t ∧ T}`.

Question [Q]: does the density `m(t, y)` of `Y_t` for `y ∈ (0,1)` solve
`∂_t m = -b ∂_y m + (σ²/2) ∂_yy m` on `(0,∞) × (0,1)`, with `m(0,y) = m₀(y)` and
`m(t,0) = m(t,1) = 0` (i.e. `lim_{y→0} m(t,y) = lim_{y→1} m(t,y) = 0`)?

The claim is stated as a universal implication. Brownian motion is given by its defining
properties: `W 0 = 0`, continuous paths, `W t - W s ~ N(0, t - s)`, and increments independent
of the past. The law of `x` is `m₀ dy` and `x` is independent of `W`. Here `m` is any
function that is `C²` on `[0,∞) × (0,1)` and is a density of `Y_t` on `(0,1)` for every
`t ≥ 0`, i.e. `P(Y_t ∈ A) = ∫_A m(t,y) dy` for Borel `A ⊆ (0,1)`. Also `m₀` is measurable
and continuous on `(0,1)`, so that the initial condition `m(0,y) = m₀(y)` is meaningful.

`T` is the infimum in `[0,∞]` of `{s > 0 : X_s ∉ (0,1)}` and `Y_t = X_{min(t,T)}`.
-/

namespace OMA.S_mo_285378

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The arithmetic Brownian motion `X_t = x + b t + σ W_t`. -/
noncomputable def X {Ω : Type} (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x ω + b * (t : ℝ) + σ * W t ω

/-- The first exit time `T = inf {t > 0 : X_t ∉ (0,1)}`, valued in `[0,∞]`. -/
noncomputable def exitTime {Ω : Type} (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  ⨅ s : {s : ℝ≥0 // 0 < s ∧ X b σ W x s ω ∉ Ioo (0 : ℝ) 1}, ((s.1 : ℝ≥0) : ℝ≥0∞)

/-- The truncated process `Y_t = X_{t ∧ T}` (for real `t ≥ 0`). -/
noncomputable def Y {Ω : Type} (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  X b σ W x (min ((t.toNNReal : ℝ≥0) : ℝ≥0∞) (exitTime b σ W x ω)).toNNReal ω

theorem main :
    ∀ (b σ : ℝ), 0 < σ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) (m0 : ℝ → ℝ) (m : ℝ → ℝ → ℝ),
      (∀ t, Measurable (W t)) → Measurable x →
      (∀ ω, Continuous fun t => W t ω) → (∀ ω, W 0 ω = 0) →
      (∀ s t : ℝ≥0, s ≤ t →
        P.map (fun ω => W t ω - W s ω) = gaussianReal 0 (t - s)) →
      (∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance)
          (⨆ u ≤ s, MeasurableSpace.comap (W u) inferInstance) P) →
      Indep (MeasurableSpace.comap x inferInstance)
        (⨆ u, MeasurableSpace.comap (W u) inferInstance) P →
      Measurable m0 → ContinuousOn m0 (Ioo (0 : ℝ) 1) →
      P.map x = volume.withDensity (fun y => ENNReal.ofReal (m0 y)) →
      ContDiffOn ℝ 2 (Function.uncurry m) (Ici (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) →
      (∀ t : ℝ, 0 ≤ t → ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo (0 : ℝ) 1 →
        P ((Y b σ W x t) ⁻¹' A) = ∫⁻ y in A, ENNReal.ofReal (m t y)) →
      (∀ t : ℝ, 0 < t → ∀ y : ℝ, 0 < y → y < 1 →
        deriv (fun s => m s y) t =
          -b * deriv (fun z => m t z) y
            + σ ^ 2 / 2 * deriv (fun z => deriv (fun w => m t w) z) y) ∧
      (∀ y : ℝ, 0 < y → y < 1 → m 0 y = m0 y) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun y => m t y) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun y => m t y) (𝓝[<] (1 : ℝ)) (𝓝 0)) := by
  sorry

end OMA.S_mo_285378
