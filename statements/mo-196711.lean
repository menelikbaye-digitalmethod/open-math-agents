import Mathlib

/-!
# One-sided fast times of Brownian motion

Source: https://mathoverflow.net/questions/196711
Credit: Sudharsan Rajendiran

Let `B_t`, `t ∈ [0,1]`, be a standard Brownian motion. A time `t` is fast up if
`limsup_{h ↘ 0} (B(t+h) - B(t)) / sqrt(2 h ln(1/h)) = 1`, and fast down if the corresponding
`liminf` is `-1`. The asker (MathOverflow, 2015) asks whether there are times that are fast up
but not fast down, and says they think the answer is yes; we state this expected answer, in the
almost-sure form: almost every path has such a time in `[0,1]`.

Conventions:
* `B : ℝ≥0 → Ω → ℝ` is a Brownian motion for `P` in the sense of Mathlib's
  `ProbabilityTheory.IsBrownianReal`.
* The limits are taken along `h → 0` with `h > 0` (the filter `𝓝[>] 0` on `ℝ≥0`).
* To avoid the junk values of `Filter.limsup` for unbounded functions, `limsup = 1` is spelled
  out: for every `ε > 0` the ratio is eventually `≤ 1 + ε` and frequently `≥ 1 - ε`; similarly
  `liminf = -1` means: for every `ε > 0` the ratio is eventually `≥ -1 - ε` and frequently
  `≤ -1 + ε`.
-/

namespace OMA.S_mo_196711

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- The normalised increment `(B(t+h) - B(t)) / sqrt(2 h ln(1/h))`. -/
noncomputable def ratio {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t h : ℝ≥0) : ℝ :=
  (B (t + h) ω - B t ω) / Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ)))

/-- `t` is a fast up time of the path `B · ω`: the `limsup` of the ratio as `h ↘ 0` is `1`. -/
def FastUp {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ 1 + ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0 : ℝ≥0), 1 - ε ≤ ratio B ω t h)

/-- `t` is a fast down time of the path `B · ω`: the `liminf` of the ratio as `h ↘ 0` is `-1`. -/
def FastDown {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), -1 - ε ≤ ratio B ω t h) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ -1 + ε)

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ᵐ ω ∂P, ∃ t : ℝ≥0, t ≤ 1 ∧ FastUp B ω t ∧ ¬ FastDown B ω t := by
  sorry

end OMA.S_mo_196711
