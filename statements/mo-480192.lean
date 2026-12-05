import Mathlib

open MeasureTheory ProbabilityTheory Matrix

namespace OMA.S_mo_480192

/-- The `p × n` real matrix whose columns are `g 0, ..., g (n - 1)` in `ℝ^p`. -/
def colMatrix {p n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j => g j i

/-- The four Moore-Penrose pseudoinverse equations for real matrices `A` and `B`. -/
def IsMoorePenrose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) : Prop :=
  A * B * A = A ∧
  B * A * B = B ∧
  (A * B)ᵀ = A * B ∧
  (B * A)ᵀ = B * A

/--
MathOverflow 480192: Parameters of Wishart distribution and generalized inverse.

Let `G = [g_1 | ... | g_n]` be a `p × n` real matrix whose columns `g_i` are i.i.d.
`N_p(0, V)` random vectors with symmetric positive definite covariance matrix `V`,
and let `S = G * Gᵀ` be the corresponding Wishart matrix.

1. (Necessity of `n ≥ p`): If `n < p`, then for every `p × n` real matrix `G`,
   `S = G * Gᵀ` is singular (`¬ IsUnit (G * Gᵀ)` and `det (G * Gᵀ) = 0`).
2. (Almost sure invertibility for `n ≥ p`): If `p ≤ n` and `V` is positive definite,
   then almost surely `S = G * Gᵀ` is positive definite and invertible.
3. (Moore-Penrose generalized inverse for `n < p`): If `n < p` and `V` is positive
   definite, then almost surely `Gᵀ * G` is positive definite and invertible, and `S`
   has a unique Moore-Penrose generalized inverse given explicitly by
   `S⁺ = G * (Gᵀ * G)⁻¹ * (Gᵀ * G)⁻¹ * Gᵀ`, which is symmetric positive semidefinite
   and satisfies `S * S⁺ = S⁺ * S = G * (Gᵀ * G)⁻¹ * Gᵀ`.
-/
theorem main :
    (∀ (p n : ℕ), n < p → ∀ (G : Matrix (Fin p) (Fin n) ℝ),
      ¬ IsUnit (G * Gᵀ) ∧ (G * Gᵀ).det = 0) ∧
    (∀ (p n : ℕ), p ≤ n → ∀ (V : Matrix (Fin p) (Fin p) ℝ), V.PosDef →
      ∀ᵐ g ∂(Measure.pi fun _ : Fin n =>
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V),
        (colMatrix g * (colMatrix g)ᵀ).PosDef ∧
        IsUnit (colMatrix g * (colMatrix g)ᵀ)) ∧
    (∀ (p n : ℕ), n < p → ∀ (V : Matrix (Fin p) (Fin p) ℝ), V.PosDef →
      ∀ᵐ g ∂(Measure.pi fun _ : Fin n =>
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) V),
        let G := colMatrix g
        let S := G * Gᵀ
        let H := (Gᵀ * G)⁻¹
        let S_pinv := G * H * H * Gᵀ
        (Gᵀ * G).PosDef ∧
        IsUnit (Gᵀ * G) ∧
        S_pinv.PosSemidef ∧
        S * S_pinv = G * H * Gᵀ ∧
        S_pinv * S = G * H * Gᵀ ∧
        ∀ X : Matrix (Fin p) (Fin p) ℝ, IsMoorePenrose S X ↔ X = S_pinv) := by
  sorry

end OMA.S_mo_480192
