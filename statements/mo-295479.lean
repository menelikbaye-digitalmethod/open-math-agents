import Mathlib

/-!
# Non-central Wishart as a mixture of central Wisharts

Source: https://mathoverflow.net/questions/295479 (Steven Pav, 18 March 2018).

The scalar non-central chi-square distribution (`p = 1`) with `n` degrees of freedom and
non-centrality parameter `λ ≥ 0` is a Poisson-weighted mixture of central chi-square
distributions `χ²_{n + 2k}` with weights `c_k = e^(-λ/2) (λ/2)^k / k!`.
MathOverflow 295479 asks whether this extends to the multivariate non-central Wishart
distribution `W_p(n, Σ, Ω)` (`p ≥ 2`, `Σ ≻ 0`, `Ω ⪰ 0`, `Ω ≠ 0`): can `W_p(n, Σ, Ω)` be
expressed as a weighted mixture of central Wishart distributions `W_p(m, Σ)`?

We formalize the complete answer (positive for `p = 1`, negative for all `p ≥ 2` and all
nonzero positive semidefinite `Ω`), together with the exact non-central Wishart mean and
moment generating function on the standard Gaussian product space:
1. Exact mean of `ncWishart n p M A` under `stdGaussianPi n p`:
   `𝔼[W_{rs}] = n (A Aᵀ)_{rs} + (Mᵀ M)_{rs}`.
2. Exact MGF of `ncWishart n p M A` under `stdGaussianPi n p` for symmetric `T` with
   `1 - 2 Aᵀ T A ≻ 0`:
   `𝔼[exp(tr(T W))] = det(I - 2 Σ T)^(-n/2) exp(tr((I - 2 T Σ)⁻¹ T Ω))`.
3. Positive theorem for `p = 1`: exact Poisson-weighted mixture of central `χ²` / `W_1` MGFs.
4. Universal impossibility theorem for `p ≥ 2`: for every positive definite `Σ` and nonzero
   positive semidefinite `Ω`, the non-central Wishart MGF is not a function of
   `det(I - 2 Σ T)` on any neighborhood of `0` inside the symmetric MGF convergence domain
   `Σ⁻¹ - 2 T ≻ 0`, hence cannot be represented as any discrete or continuous (even signed)
   mixture of central Wishart MGFs `W_p(m, Σ)`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace OMA.S_mo_295479

/-- Standard Gaussian product measure on `n × p` i.i.d. `𝒩(0, 1)` entries. -/
noncomputable def stdGaussianPi (n p : ℕ) : Measure ((Fin n × Fin p) → ℝ) :=
  Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 1)

/-- Non-central Wishart random matrix `W = ∑ᵢ Xᵢ Xᵢᵀ` with `Xᵢ = Mᵢ + A zᵢ`,
`zᵢ ~ 𝒩(0, I_p)` i.i.d., covariance `Σ = A Aᵀ`, and non-centrality matrix `Ω = Mᵀ M`. -/
noncomputable def ncWishart (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (ω : (Fin n × Fin p) → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin n,
    Matrix.vecMulVec
      (fun j => M i j + (A.mulVec (fun k => ω (i, k))) j)
      (fun j => M i j + (A.mulVec (fun k => ω (i, k))) j)

/-- Moment generating function `det(I - 2 Σ T)^(-m/2)` of the central Wishart distribution
`W_p(m, Σ)`. -/
noncomputable def centralWishartMGF {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (m : ℝ)
    (T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Matrix.det (1 - 2 • (S * T))) ^ (-m / 2)

/-- Moment generating function `det(I - 2 Σ T)^(-n/2) exp(tr((I - 2 T Σ)⁻¹ T Ω))` of the
non-central Wishart distribution `W_p(n, Σ, Ω)`. -/
noncomputable def ncWishartMGF {p : ℕ} (S Ω : Matrix (Fin p) (Fin p) ℝ) (n : ℝ)
    (T : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Matrix.det (1 - 2 • (S * T))) ^ (-n / 2) *
    Real.exp (Matrix.trace ((1 - 2 • (T * S))⁻¹ * T * Ω))

theorem main :
    (∀ (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
        (r s : Fin p),
      ∫ ω, ncWishart n p M A ω r s ∂stdGaussianPi n p =
        (n : ℝ) * (A * Aᵀ) r s + (Mᵀ * M) r s) ∧
    (∀ (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) (A T : Matrix (Fin p) (Fin p) ℝ),
      Tᵀ = T →
      (1 - 2 • (Aᵀ * T * A)).PosDef →
      ∫ ω, Real.exp (Matrix.trace (T * ncWishart n p M A ω)) ∂stdGaussianPi n p =
        ncWishartMGF (A * Aᵀ) (Mᵀ * M) (n : ℝ) T) ∧
    (∀ (n σ lam t : ℝ),
      0 < σ → 0 ≤ lam → 2 * σ * t < 1 →
      (∀ k : ℕ, 0 ≤ Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) ∧
      HasSum (fun k : ℕ =>
        Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) 1 ∧
      HasSum (fun k : ℕ =>
        (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
          (1 - 2 * σ * t) ^ (-(n + 2 * (k : ℝ)) / 2))
        ((1 - 2 * σ * t) ^ (-n / 2) * Real.exp (lam * t / (1 - 2 * σ * t))) ∧
      HasSum (fun k : ℕ =>
        (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
          centralWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ) (n + 2 * (k : ℝ))
            (Matrix.of fun (_ _ : Fin 1) => t))
        (ncWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ) (Matrix.of fun (_ _ : Fin 1) => lam) n
          (Matrix.of fun (_ _ : Fin 1) => t))) ∧
    (∀ (p : ℕ), 2 ≤ p →
      ∀ (n : ℝ) (S Ω : Matrix (Fin p) (Fin p) ℝ),
      S.PosDef → Ω.PosSemidef → Ω ≠ 0 →
      ∀ (δ : ℝ), 0 < δ →
      (¬ ∃ F : ℝ → ℝ, ∀ T : Matrix (Fin p) (Fin p) ℝ,
        Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
        ncWishartMGF S Ω n T = F (Matrix.det (1 - 2 • (S * T)))) ∧
      (¬ ∃ (c m : ℕ → ℝ), ∀ T : Matrix (Fin p) (Fin p) ℝ,
        Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
        ncWishartMGF S Ω n T = ∑' k, c k * centralWishartMGF S (m k) T)) := by
  sorry

end OMA.S_mo_295479
