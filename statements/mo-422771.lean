import Mathlib

/-! # Stochastic dynamics: how do the random matrix and coupling strength affect local-field variance?
https://mathoverflow.net/questions/422771 -/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_422771

/-- A frozen output profile (or a profile in a law where the incoming row is
fresh) gives a local-field variance proportional to its mean squared output.
Strict increase compares the same nonzero profile. In contrast the recurrent
update with zero-preserving activation admits the zero trajectory at any size
and coupling, even for reused weights. -/
theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {N : ℕ} (hN : 0 < N) (W : Fin N → Ω → ℝ),
      iIndepFun W μ → (∀ j, HasGaussianLaw (W j) μ) →
      (∀ j, Var[W j; μ] = 1 / (N : ℝ)) →
      ∀ s : Fin N → ℝ,
        (∀ g : ℝ, Var[(fun ω => ∑ j, (g * W j ω) * s j); μ] =
          g ^ 2 * ((∑ j, s j ^ 2) / (N : ℝ))) ∧
        (∀ a b : ℝ, 0 ≤ a → a < b → (∃ j, s j ≠ 0) →
          Var[(fun ω => ∑ j, (a * W j ω) * s j); μ] <
          Var[(fun ω => ∑ j, (b * W j ω) * s j); μ])) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N : ℕ) (J : Fin N → Fin N → Ω → ℝ) (g : ℝ) (φ : ℝ → ℝ), φ 0 = 0 →
      ∃ h : ℕ → Fin N → Ω → ℝ,
        (∀ i ω, h 0 i ω = 0) ∧
        (∀ t i ω, h (t+1) i ω = ∑ j, J i j ω * φ (g * h t j ω)) ∧
        (∀ t i, Var[h t i; μ] = 0)) := by sorry

end OMA.S_mo_422771
