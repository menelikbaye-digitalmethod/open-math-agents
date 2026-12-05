import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Distribution of the Quadratic Complex Gaussian Form `Xᴴ A X` (Weighted Complex Wishart)

Source: https://mathoverflow.net/questions/273938

The question asks:
  Assume a positive semi-definite $M \times M$ matrix $A$, not with full rank, and an
  $M \times N$ matrix $X$, where $M > N$. The elements of $X$ are independent, zero-mean
  complex Gaussian with variance $1/M$. What is the distribution of $X^H A X$?

This is characterized completely by the exact moment generating function (Laplace transform),
its central complex Wishart specialization when $A$ is a scaled projection, its exact first
and second moments, and the exact Wishart dichotomy showing that $X^H A X$ fails to be a
central complex Wishart matrix whenever $A$ has two distinct positive eigenvalues.

Reading choices:
* $X(\omega) \in \mathbb{C}^{M \times N}$ with i.i.d. circularly symmetric complex Gaussian
  entries $X_{ij} \sim \mathcal{CN}(0, 1/M)$ is realized on the standard real Gaussian product
  space `stdRealGaussian M N := Measure.pi (fun _ => gaussianReal 0 1)` indexed by
  `Fin M × Fin N × Bool` via
  `X_{ij} = (1 / √(2 M)) * (ω (i, j, false) + i * ω (i, j, true))`.
* The results hold for all $M \ge 1, N \ge 1$ and all Hermitian positive semidefinite
  $A \in \mathbb{C}^{M \times M}$ (`A.PosSemidef`), including all rank-deficient $A$ and
  all $M > N$.
* `main` states all four parts of the characterization:
  1. Exact MGF `𝔼[exp(Re tr(T Xᴴ A X))] = ∏_{k,j} (1 - λ_k τ_j / M)⁻¹ = (∏_k Re det(I_N - (λ_k/M) T))⁻¹`,
     uniquely determining the distribution as a weighted sum `∑_k λ_k y_kᴴ y_k` of independent
     rank-1 complex Wishart matrices.
  2. Exact central complex Wishart specialization: if `A² = c A` (`c > 0`), then the MGF equals
     `det(I_N - (c/M) T)^(-r)` where `r = rank(A)` is the number of nonzero eigenvalues of `A`.
  3. Exact mean `𝔼[Xᴴ A X] = (tr(A) / M) I_N` and expected squared Frobenius norm
     `𝔼[Re tr((Xᴴ A X)²)] = (N (Re tr A)² + N² Re tr(A²)) / M²`.
  4. Exact Wishart dichotomy: if `A` has two distinct positive eigenvalues, the scalar MGF
     `∏_k (1 - λ_k t / M)⁻¹` cannot coincide with any Wishart MGF `(1 - σ t)^(-r)` (`σ, r > 0`)
     on any neighborhood of `0`.
-/

namespace OMA.S_mo_273938

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

/-- Product measure of `2 M N` independent standard real Gaussian random variables `N(0, 1)`. -/
noncomputable def stdRealGaussian (M N : ℕ) : Measure ((Fin M × Fin N × Bool) → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

/-- `M × N` complex matrix with i.i.d. circularly symmetric `𝒞𝒩(0, 1 / M)` entries. -/
noncomputable def complexGaussMat (M N : ℕ) (ω : (Fin M × Fin N × Bool) → ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun i j =>
    ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
      ((ω (i, j, false) : ℂ) + Complex.I * (ω (i, j, true) : ℂ))

/-- The quadratic complex Gaussian form `Xᴴ A X`. -/
noncomputable def quadForm {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (ω : (Fin M × Fin N × Bool) → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (complexGaussMat M N ω)ᴴ * A * complexGaussMat M N ω

theorem main :
    (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef)
        (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian),
        (∀ (k : Fin M) (j : Fin N),
          hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ) < 1) →
        (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          ∏ k : Fin M, ∏ j : Fin N,
            (1 - hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ))⁻¹) ∧
        (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          (∏ k : Fin M,
            ((1 - ((hA.isHermitian.eigenvalues k / (M : ℝ) : ℝ) : ℂ) • T).det).re)⁻¹)) ∧
    (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef) (c : ℝ),
        0 < c → A * A = (c : ℂ) • A →
        ∀ (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian),
          (∀ j : Fin N, c * hT.eigenvalues j / (M : ℝ) < 1) →
          ∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
            (∏ j : Fin N, (1 - c * hT.eigenvalues j / (M : ℝ))⁻¹) ^
              (Finset.univ.filter (fun k : Fin M => hA.isHermitian.eigenvalues k ≠ 0)).card) ∧
    (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ), A.PosSemidef →
        (∀ r s : Fin N,
          ∫ ω, quadForm A ω r s ∂stdRealGaussian M N =
            if r = s then A.trace / (M : ℂ) else 0) ∧
        (∫ ω, ((quadForm A ω * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          ((N : ℝ) * (A.trace.re) ^ 2 + (N : ℝ) ^ 2 * ((A * A).trace.re)) / ((M : ℝ) ^ 2))) ∧
    (∀ (M : ℕ), 0 < M →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef),
        (∃ k₁ k₂ : Fin M,
          0 < hA.isHermitian.eigenvalues k₁ ∧
          0 < hA.isHermitian.eigenvalues k₂ ∧
          hA.isHermitian.eigenvalues k₁ ≠ hA.isHermitian.eigenvalues k₂) →
        ¬ ∃ (σ r δ : ℝ), 0 < σ ∧ 0 < r ∧ 0 < δ ∧
          ∀ t : ℝ, |t| < δ →
            (∏ k : Fin M, (1 - hA.isHermitian.eigenvalues k * t / (M : ℝ))⁻¹) =
              (1 - σ * t) ^ (-r)) := by
  sorry

end OMA.S_mo_273938
