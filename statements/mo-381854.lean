import Mathlib

/-!
# Sample continuity and continuous modifications of Gaussian processes

MathOverflow question 381854 asks whether a real-valued Gaussian process on
Euclidean space is almost surely sample continuous if and only if it has an
almost surely sample continuous modification. A modification agrees almost
surely at each fixed index, with the exceptional set allowed to depend on it.
https://mathoverflow.net/questions/381854
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_381854

theorem main :
    ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : (Fin n → ℝ) → Ω → ℝ), (∀ t, Measurable (X t)) → IsGaussianProcess X P →
        ((∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ↔
          ∃ Y : (Fin n → ℝ) → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
            (∀ t, X t =ᵐ[P] Y t) ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) := by
  sorry

end OMA.S_mo_381854
