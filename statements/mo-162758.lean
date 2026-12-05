import Mathlib

/-!
# Equivalence of Gaussian measures on Hilbert space

Source: https://mathoverflow.net/questions/162758

The author's follow-up comment specifies conjugating the covariance by a
permutation of its eigenvectors. This is the covariance of the pushforward
by the inverse of the corresponding orthogonal operator. The negative
answer is stated as the existence of a pair for which all permutations fail.
-/

namespace OMA.S_mo_162758

open MeasureTheory ProbabilityTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

def CenteredNondegenerate (μ : Measure E) : Prop :=
  IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧ Function.Injective (covarianceOperator μ)

theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E)
      (_ : MeasurableSpace E) (_ : BorelSpace E)
      (μ ν : Measure E) (ι : Type) (a b : HilbertBasis ι ℝ E)
      (v : ι → ℝ) (Q : E →L[ℝ] E),
        CenteredNondegenerate μ ∧ CenteredNondegenerate ν ∧
        Q.IsPositive ∧ Q.comp Q = covarianceOperator μ ∧
        (∀ i, covarianceOperator μ (a i) = v i • a i) ∧
        (∀ i, covarianceOperator ν (b i) = v i • b i) ∧
        (∀ i, b i ∈ Set.range Q) ∧
        ¬ ∃ (σ : Equiv.Perm ι) (R : E ≃ₗᵢ[ℝ] E),
          (∀ i, R (b i) = b (σ i)) ∧ ν.map R.symm ≪ μ := by
  sorry

end OMA.S_mo_162758
