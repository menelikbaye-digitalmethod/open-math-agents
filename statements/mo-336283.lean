import Mathlib

/-! Source: https://mathoverflow.net/questions/336283 -/

namespace OMA.S_mo_336283

open MeasureTheory

/-- A measurable separable L²-valued random variable has a jointly measurable representative on the original space, with measurable almost-everywhere sign and strict threshold events. -/
theorem main : ∀ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (U : Ω → Lp ℝ 2 μ), Measurable[_, borel (Lp ℝ 2 μ)] U →
  (∃ u : Ω × X → ℝ, Measurable u ∧ ∀ ω, (fun x => u (ω, x)) =ᵐ[μ] U ω) ∧
  MeasurableSet {ω | ∀ᵐ x ∂μ, 0 ≤ U ω x} ∧
  ∀ c : ℝ, MeasurableSet {ω | ∀ᵐ x ∂μ, U ω x < c} := by sorry

end OMA.S_mo_336283
