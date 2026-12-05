import Mathlib

/-!
# Regression with correlation structure

Source: https://mathoverflow.net/questions/164933
Credit: @pankajarm

What is stated:
In a two-equation linear regression model with n subjects and an identical n x p design matrix X
(with X^T X invertible) for both responses, let X* = I_2 otimes X be the block-diagonal stacked
design matrix and Sigma_eps = Sigma otimes I_n be the correlated error covariance matrix for an
invertible 2 x 2 response covariance matrix Sigma. Then the generalized least squares (GLS)
parameter estimates coincide identically with the separate equation-by-equation ordinary least
squares (OLS) estimates, and the within-equation blocks of the GLS covariance matrix (hence all
variances and standard errors of each response's parameter estimates) coincide identically with
those of the separate OLS models.

Reading choices:
- We formalize the two-response model for arbitrary sample size n and number of covariates p
  (covering the asker's n x 2 example as p = 2) with full column rank encoded by
  IsUnit (X.transpose * X).det.
- The correlated error covariance across n independent subjects with 2 x 2 within-subject
  covariance matrix Sigma is modeled as the Kronecker product Matrix.kronecker Sigma 1, and
  the block-diagonal design matrix diag(X, X) as Matrix.kronecker 1 X.
- Invertibility of Sigma (which holds for every positive-definite 2 x 2 covariance matrix with
  sigma_1^2 * sigma_2^2 > rho^2) is stated as IsUnit Sigma.det.
- Equality of standard errors follows immediately from equality of the diagonal covariance blocks
  ((X*^T Sigma_eps^-1 X*)^-1) ((k, j1), (k, j2)) = Sigma k k * (X^T X)^-1 j1 j2.

Asks left out:
- None; both parts of the question (whether the parameter estimates and whether their standard
  errors differ between the independent OLS model and the correlated GLS model) are answered.

How it is settled:
Settled in the negative (neither the estimates nor their standard errors differ): this is
Zellner's theorem for seemingly unrelated regressions with identical regressors, proved via the
mixed-product and inverse identities for Kronecker products.
-/

namespace OMA.S_mo_164933

open scoped Matrix Kronecker

/-- Block-diagonal stacked design matrix `diag(X, X) = I_2 ⊗ X`. -/
def stackedDesign {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin p) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X

/-- Stacked error covariance matrix `S ⊗ I_n` for `n` independent subjects with
within-subject response covariance `S`. -/
def stackedCov {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Generalized least squares (GLS) estimator `(X*ᵀ Σ_ε⁻¹ X*)⁻¹ X*ᵀ Σ_ε⁻¹ y*`. -/
noncomputable def glsEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 × Fin n → ℝ) : Fin 2 × Fin p → ℝ :=
  let Xstar := stackedDesign X
  let W := (stackedCov (n := n) S)⁻¹
  ((Xstarᵀ * W * Xstar)⁻¹ * Xstarᵀ * W).mulVec y

/-- Covariance matrix `(X*ᵀ Σ_ε⁻¹ X*)⁻¹` of the GLS estimator. -/
noncomputable def glsCov {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  let Xstar := stackedDesign X
  let W := (stackedCov (n := n) S)⁻¹
  (Xstarᵀ * W * Xstar)⁻¹

/-- Ordinary least squares (OLS) estimator `(Xᵀ X)⁻¹ Xᵀ y_k` for a single response. -/
noncomputable def olsEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (yk : Fin n → ℝ) :
    Fin p → ℝ :=
  ((Xᵀ * X)⁻¹ * Xᵀ).mulVec yk

theorem main :
    ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 2 × Fin n → ℝ),
      IsUnit (Xᵀ * X).det →
      IsUnit S.det →
      (∀ (k : Fin 2) (j : Fin p),
        glsEstimate X S y (k, j) = olsEstimate X (fun i => y (k, i)) j) ∧
      (∀ (k : Fin 2) (j₁ j₂ : Fin p),
        glsCov X S (k, j₁) (k, j₂) = S k k * (Xᵀ * X)⁻¹ j₁ j₂) := by
  sorry

end OMA.S_mo_164933
