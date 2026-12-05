import Mathlib

/-!
# What are the predictive implications of conditional non-commutative probability?

Source: https://mathoverflow.net/questions/412327
Credit: @bry789123-star

The post sets up finite-dimensional quantum probability: a state `S` is a positive
semi-definite trace-1 operator, an observable `X` is self-adjoint, and Born's rule gives the
eigenvalue `λ` of `X` the probability `tr(Proj_{E_{X,λ}} S)`, where `Proj_{E_{X,λ}}` is the
orthogonal projection onto the eigenspace of `λ`. It states that these probabilities sum to 1
because `S = Σ_λ Proj_{E_{X,λ}} S`. Both identities are stated here on `ℂ^n` with its standard
inner product (sum over the eigenvalues of `X`). The post's question about conditional
probabilities is not what is stated.
-/

namespace OMA.S_mo_412327

theorem main : ∀ (n : ℕ) (X S : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
    X.IsSymmetric → S.IsPositive → LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) S = 1 →
    (∑ μ : Module.End.Eigenvalues X,
        (Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap ∘ₗ S) = S ∧
    (∑ μ : Module.End.Eigenvalues X,
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n))
          ((Module.End.eigenspace X (μ : ℂ)).starProjection.toLinearMap ∘ₗ S)) = 1 := by
  sorry

end OMA.S_mo_412327
