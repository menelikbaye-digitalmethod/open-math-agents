import Mathlib

/-!
# Analytic function with values in L^1

Source: https://mathoverflow.net/questions/479629

Suppose `(Ω, Σ, μ)` is an arbitrary measure space, `D = {z ∈ ℂ : |z| < 1}` is
the open unit disk, and `F : D → L^1(μ)` is analytic on `D`. Does there exist
a representative `g : ℂ → Ω → ℂ` of `F` (meaning `g z =ᵐ[μ] F z` for every
`z ∈ D`) such that for `μ`-almost every `ω ∈ Ω`, `z ↦ g z ω` is analytic
on `D`, without imposing any additional condition on `(Ω, Σ, μ)`?
-/

namespace OMA.S_mo_479629

open MeasureTheory

/-- Every analytic function from the open unit disk `Metric.ball (0 : ℂ) 1` into
`Lp ℂ 1 μ`, for an arbitrary measure space `(Ω, μ)`, admits a representative
`g : ℂ → Ω → ℂ` with `g z =ᵐ[μ] F z` for all `z ∈ Metric.ball 0 1` such that
`z ↦ g z ω` is analytic on `Metric.ball 0 1` for `μ`-almost every `ω`. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (F : ℂ → Lp ℂ 1 μ),
      AnalyticOnNhd ℂ F (Metric.ball 0 1) →
      ∃ g : ℂ → Ω → ℂ,
        (∀ z ∈ Metric.ball (0 : ℂ) 1, g z =ᵐ[μ] F z) ∧
        (∀ᵐ ω ∂μ, AnalyticOnNhd ℂ (fun z => g z ω) (Metric.ball 0 1)) := by
  sorry

end OMA.S_mo_479629
