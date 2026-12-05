import Mathlib

/-!
# The geometry of PLS shrinkages

Source: https://arxiv.org/abs/2510.14430

Formalization of the Frank-Friedman (1993) / Kramer-Sugiyama (2011) conjecture on
the Generalized Degrees of Freedom (GDoF) of Partial Least Squares (PLS) regression
with `n` directions on `m` principal axes, as formulated in Section 2 and Section 4.2
of arXiv:2510.14430.
-/

namespace OMA.S_arxiv_2510_14430

noncomputable section

/-- The `m x n` Vandermonde matrix associated to the eigenvalue vector `lam`. -/
def vandermonde (m n : ℕ) (lam : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => lam i ^ (j : ℕ)

/-- The `m x n` Krylov matrix `K = diag(y) * V`. -/
def plsK (m n : ℕ) (lam y : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.diagonal y * vandermonde m n lam

/-- The `m x m` PLS oblique projection matrix `P = Λ * K * (Kᵀ * Λ * K)⁻¹ * Kᵀ`. -/
def plsP (m n : ℕ) (lam y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let Λ := Matrix.diagonal lam
  let K := plsK m n lam y
  Λ * K * (Matrix.transpose K * Λ * K)⁻¹ * Matrix.transpose K

/-- The `m x m` shrinkage operator `Q = Λ * V * (Kᵀ * Λ * K)⁻¹ * Vᵀ * diag(y^2)`. -/
def plsQ (m n : ℕ) (lam y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let Λ := Matrix.diagonal lam
  let V := vandermonde m n lam
  let K := plsK m n lam y
  let Ψ := Matrix.diagonal fun i => y i ^ 2
  Λ * V * (Matrix.transpose K * Λ * K)⁻¹ * Matrix.transpose V * Ψ

/-- The PLS shrinkage vector `ω = Q *ᵥ 1`. -/
def plsOmega (m n : ℕ) (lam y : Fin m → ℝ) : Fin m → ℝ :=
  Matrix.mulVec (plsQ m n lam y) fun _ => 1

/-- The PLS Jacobian `J = (I - 2 * P) * diag(ω) + 2 * P`. -/
def plsJac (m n : ℕ) (lam y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let P := plsP m n lam y
  ((1 : Matrix (Fin m) (Fin m) ℝ) - (2 : ℝ) • P) * Matrix.diagonal (plsOmega m n lam y) +
    (2 : ℝ) • P

/-- The multivariate normal distribution `N(μ, σ^2 * diag(lam))` on `Fin m → ℝ`. -/
def plsMeasure (m : ℕ) (lam μ : Fin m → ℝ) (σ : ℝ) : MeasureTheory.Measure (Fin m → ℝ) :=
  MeasureTheory.Measure.pi fun i =>
    ProbabilityTheory.gaussianReal (μ i) (σ ^ 2 * lam i).toNNReal

/-- The Generalized Degrees of Freedom `GDoF = E[tr(J(y))]` of `n`-direction PLS. -/
def plsGDoF (m n : ℕ) (lam μ : Fin m → ℝ) (σ : ℝ) : ℝ :=
  ∫ y, Matrix.trace (plsJac m n lam y) ∂(plsMeasure m lam μ σ)

end

/-- Frank-Friedman / Kramer-Sugiyama conjecture: for `1 ≤ n < m`, strictly decreasing
positive eigenvalues `lam`, mean `μ`, and noise scale `σ > 0`, `GDoF > n`. -/
theorem main :
    ∀ (m n : ℕ), 1 ≤ n → n < m →
      ∀ (lam μ : Fin m → ℝ), StrictAnti lam → (∀ i, 0 < lam i) →
        ∀ (σ : ℝ), 0 < σ →
          (n : ℝ) < plsGDoF m n lam μ σ := by
  sorry

end OMA.S_arxiv_2510_14430
