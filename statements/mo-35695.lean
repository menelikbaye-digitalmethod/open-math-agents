import Mathlib

/-!
# Is the infimum of the Ky Fan metric achieved?

Source: https://mathoverflow.net/questions/35695
Credit: Sudharsan Rajendiran

On the probability space `Ω = (0, 1)` with its Borel sets and Lebesgue measure `λ`, the Ky Fan
metric of random variables `W, Z` is `α(W, Z) = inf {ε > 0 : λ(|W - Z| ≥ ε) ≤ ε}`. Fix
`X(ω) = ω`. The asker asks whether, for every probability measure `μ` on `ℝ`, there is a random
variable `Y` on this space with law `μ` such that
`α(X, Y) = inf {α(X, Z) : law(Z) = μ}`, and gives reasons why this may be true. We state the
positive answer.

Conventions: we model `Ω` as `ℝ` with the measure `λ = volume.restrict (Set.Ioo 0 1)`
(Lebesgue measure on `(0, 1)`), so random variables are measurable maps `ℝ → ℝ` (only their
values on `(0, 1)` matter) and the law of `Z` is `λ.map Z`. The infimum is attained exactly when
some `Y` with law `μ` satisfies `α(X, Y) ≤ α(X, Z)` for every `Z` with law `μ`.
-/

namespace OMA.S_mo_35695

open MeasureTheory

/-- Lebesgue measure on `(0, 1)`. -/
noncomputable def lam : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The Ky Fan metric `α(W, Z) = inf {ε > 0 : λ(|W - Z| ≥ ε) ≤ ε}`. -/
noncomputable def kyFan (W Z : ℝ → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε}

theorem main :
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      ∃ Y : ℝ → ℝ, Measurable Y ∧ lam.map Y = μ ∧
        ∀ Z : ℝ → ℝ, Measurable Z → lam.map Z = μ → kyFan id Y ≤ kyFan id Z := by
  sorry

end OMA.S_mo_35695
