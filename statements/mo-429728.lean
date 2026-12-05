import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Expected Frobenius norm squared of Wishart matrices

Source: https://mathoverflow.net/questions/429728

Let `x₁, …, x_b` be i.i.d. `d`-dimensional Gaussian random vectors with mean `μ ∈ ℝ^d` and
covariance `Σ = A Aᵀ`, realized on the product standard Gaussian space
`stdGaussianPi b d = Measure.pi (fun _ : Fin b × Fin d => gaussianReal 0 1)` via
`x_i(ω) = μ + A.mulVec (fun k => ω (i, k))`.

Define the empirical second-moment (scaled Wishart) matrix
`S_b(ω) = (1 / b) ∑ᵢ x_i(ω) x_i(ω)ᵀ`, its squared Frobenius norm `f_b(ω) = ‖S_b(ω)‖_F²`, and
the limiting second-moment matrix `M = Σ + μ μᵀ` with `f_∞ = ‖M‖_F²`.

We formalize and prove:
1. Exact single-sample fourth-moment formula:
   `𝔼[f_1] = (Tr Σ + ‖μ‖²)² + 2 Tr(Σ²) + 4 μᵀ Σ μ`.
2. Exact affine `1 / b` dependence for all `b ≥ 1`:
   `𝔼[f_b] = (1 / b) 𝔼[f_1] + ((b - 1) / b) f_∞`.
3. Centered Wishart specialization (`μ = 0`):
   `𝔼[f_b] = ((b + 1) / b) Tr(Σ²) + (1 / b) (Tr Σ)²`.
4. Exact `L²` Frobenius concentration:
   `𝔼[‖S_b - M‖_F²] = (1 / b) (𝔼[f_1] - f_∞)`.
5. Exact reciprocal-expectation identity `b / 𝔼[f_b] = b² / (𝔼[f_1] + (b - 1) f_∞)` and the
   corresponding Jensen lower bound `𝔼[b / f_b] ≥ b² / (𝔼[f_1] + (b - 1) f_∞)` whenever
   `f_b > 0` a.e. and `b / f_b` is integrable.
-/

namespace OMA.S_mo_429728

open MeasureTheory ProbabilityTheory Matrix

/-- Product probability measure of `b * d` i.i.d. standard Gaussian variables `𝒩(0, 1)`. -/
noncomputable def stdGaussianPi (b d : ℕ) : Measure ((Fin b × Fin d) → ℝ) :=
  Measure.pi (fun _ : Fin b × Fin d => gaussianReal 0 1)

/-- The `i`-th Gaussian sample vector `x_i(ω) = μ + A z_i(ω) ~ 𝒩(μ, A Aᵀ)`. -/
def sampleVec {b d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ω : (Fin b × Fin d) → ℝ) (i : Fin b) : Fin d → ℝ :=
  μ + A.mulVec (fun k => ω (i, k))

/-- Empirical second-moment (scaled Wishart) matrix `S_b(ω) = (1 / b) ∑ᵢ x_i(ω) x_i(ω)ᵀ`. -/
noncomputable def empiricalSecondMoment (b : ℕ) {d : ℕ} (μ : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (ω : (Fin b × Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (b : ℝ)) • ∑ i : Fin b, Matrix.vecMulVec (sampleVec μ A ω i) (sampleVec μ A ω i)

/-- Squared Frobenius norm `‖B‖_F² = ∑_{p, q} B_{p, q}²`. -/
def frobSq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ p : Fin d, ∑ q : Fin d, (B p q) ^ 2

/-- The Wishart squared Frobenius norm random variable `f_b(ω) = ‖S_b(ω)‖_F²`. -/
noncomputable def fB (b : ℕ) {d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ω : (Fin b × Fin d) → ℝ) : ℝ :=
  frobSq (empiricalSecondMoment b μ A ω)

/-- Population second-moment matrix `M = A Aᵀ + μ μᵀ`. -/
def secondMoment {d : ℕ} (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A * Aᵀ + Matrix.vecMulVec μ μ

theorem main :
    ∀ (b d : ℕ), 0 < b →
    ∀ (μ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
      let Cov := A * Aᵀ
      let M := secondMoment μ A
      let f_inf := frobSq M
      (∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d =
        (Cov.trace + ∑ j : Fin d, (μ j) ^ 2) ^ 2 + 2 * (Cov * Cov).trace +
          4 * dotProduct μ (Cov.mulVec μ)) ∧
      (∫ ω, fB b μ A ω ∂stdGaussianPi b d =
        (1 / (b : ℝ)) * (∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) +
          (((b : ℝ) - 1) / (b : ℝ)) * f_inf) ∧
      (∫ ω, fB b 0 A ω ∂stdGaussianPi b d =
        (((b : ℝ) + 1) / (b : ℝ)) * (Cov * Cov).trace + (1 / (b : ℝ)) * (Cov.trace) ^ 2) ∧
      (∫ ω, frobSq (empiricalSecondMoment b μ A ω - M) ∂stdGaussianPi b d =
        (1 / (b : ℝ)) * ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) - f_inf)) ∧
      ((b : ℝ) / (∫ ω, fB b μ A ω ∂stdGaussianPi b d) =
        (b : ℝ) ^ 2 / ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) + ((b : ℝ) - 1) * f_inf)) ∧
      ((∀ᵐ ω ∂stdGaussianPi b d, 0 < fB b μ A ω) →
        Integrable (fun ω => (b : ℝ) / fB b μ A ω) (stdGaussianPi b d) →
        (b : ℝ) ^ 2 / ((∫ ω, fB 1 μ A ω ∂stdGaussianPi 1 d) + ((b : ℝ) - 1) * f_inf) ≤
          ∫ ω, (b : ℝ) / fB b μ A ω ∂stdGaussianPi b d) := by
  sorry

end OMA.S_mo_429728
