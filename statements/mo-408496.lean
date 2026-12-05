import Mathlib

/-!
# Conditional probability of the maximum and minimum of Brownian motion

Source: https://mathoverflow.net/questions/408496
Credit: Sudharsan Rajendiran

Let `W` be a standard Brownian motion, `m_t = inf_{s ≤ t} W_s` and `M_t = sup_{s ≤ t} W_s`.
For `0 < α₁ < α₂ ≤ 1`, `0 < a₁ < a₂` and `b > 0`, the asker (MathOverflow, 2021) asks whether
`P(m_1 ≥ -b | M_{α₁} ≤ a₁, M_{α₂} ≤ a₂) ≥ P(m_1 ≥ -b | M_1 ≤ a₁)`,
and conjectures it holds (heuristically, conditioning on `M_1 ≤ a₁` pushes the path lower).
The asker also wants the analogous inequality for any finite increasing sequences of times and
levels, but asks for a proof at least in the case of two constraints; we state that case.

Conventions:
* `W : ℝ≥0 → Ω → ℝ` is a Brownian motion for the probability measure `P` in the sense of
  Mathlib's `ProbabilityTheory.IsBrownianReal`; we additionally assume (as is standard, by
  passing to a continuous version) that every path `t ↦ W t ω` is continuous, so the events
  below are measurable.
* `M_t ≤ a` is written as `∀ s ≤ t, W s ω ≤ a`, and `m_1 ≥ -b` as `∀ s ≤ 1, -b ≤ W s ω`.
* Conditional probabilities use `ProbabilityTheory.cond P A E = P(E | A)`.
-/

namespace OMA.S_mo_408496

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The event `m_1 ≥ -b`: the path stays above `-b` on `[0,1]`. -/
def minEvent {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (b : ℝ) : Set Ω :=
  {ω | ∀ s : ℝ≥0, s ≤ 1 → -b ≤ W s ω}

/-- The event `M_t ≤ a`: the path stays below `a` on `[0,t]`. -/
def maxEvent {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (a : ℝ) : Set Ω :=
  {ω | ∀ s : ℝ≥0, s ≤ t → W s ω ≤ a}

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → (∀ ω, Continuous (fun t => W t ω)) →
      ∀ (α₁ α₂ : ℝ≥0) (a₁ a₂ b : ℝ), 0 < α₁ → α₁ < α₂ → α₂ ≤ 1 → 0 < a₁ → a₁ < a₂ → 0 < b →
        cond P (maxEvent W 1 a₁) (minEvent W b) ≤
          cond P (maxEvent W α₁ a₁ ∩ maxEvent W α₂ a₂) (minEvent W b) := by
  sorry

end OMA.S_mo_408496
