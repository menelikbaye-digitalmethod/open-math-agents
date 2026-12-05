import Mathlib

namespace OMA.S_mo_56853

open MeasureTheory

/-- MathOverflow 56853 asks for a Borel map pushing μ forward to ν.
The distance bound holds on the support of the given coupling γ.
The two marginal identities express that γ couples μ and ν. -/
theorem main :
    ∀ (n : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → μ.Regular → ν.Regular →
      ∀ γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        (∀ p ∈ γ.support, dist p.1 p.2 ≤ 1) →
        μ ≪ volume →
        ∃ s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Measurable s ∧ μ.map s = ν := by sorry

end OMA.S_mo_56853
