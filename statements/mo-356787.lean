import Mathlib

/-!
# Which orthant probabilities are the largest? (For a multivariate normal distribution)

Source: https://mathoverflow.net/questions/356787
Credit: @jaredwilder

READING CHOICES:
- The source conjectures that for a centered multivariate Gaussian with exactly two distinct
  covariance eigenvalues, orthant probability increases with the norm of the sign vector's
  projection onto the larger-eigenvalue eigenspace.
- An arbitrary centered Gaussian covariance is represented as A*Aᵀ, where A is a real
  n-by-m matrix applied to m independent standard normal variables. Varying m and A
  captures every positive-semidefinite covariance, including the nondegenerate case.
- Signs are functions Fin n → ℝ taking exactly the values 1 and -1.
- Orthants use weak inequalities ε_i X_i ≥ 0, exactly as in the source.
- The covariance eigenvalue condition uses a matrix polynomial annihilator together with
  inequality from both scalar matrices to require exactly two distinct eigenvalues.
  Covariances are real symmetric by construction. The smaller eigenvalue may be zero.
- Every sign vector has squared norm n, so comparison of its high-eigenspace projection
  norm is EXACTLY equivalent to comparison of εᵀΣ ε when λ_hi>λ_lo:
    εᵀΣ ε = λ_lo*n + (λ_hi-λ_lo)*||Proj_hi ε||².
  We use εᵀΣ ε as an equivalent algebraic form of the comparison; no cases are omitted.
- Probability is the measure of the orthant event under the product standard normal law.
- The requested conjecture is a universal implication between two orthant probabilities,
  not a claim about one preselected pair of patterns or dimensions.
-/

namespace OMA.S_mo_356787
open MeasureTheory ProbabilityTheory

noncomputable def normalProduct (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => gaussianReal 0 1)

def gram {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * A.transpose

def hasTwoEigenvalues {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hi lo : ℝ) : Prop :=
  0 ≤ lo ∧ lo < hi ∧
  (M - hi • (1 : Matrix (Fin n) (Fin n) ℝ)) *
    (M - lo • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 ∧
  M ≠ hi • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
  M ≠ lo • (1 : Matrix (Fin n) (Fin n) ℝ)

def isSign {n : ℕ} (ε : Fin n → ℝ) : Prop :=
  ∀ i, ε i = 1 ∨ ε i = -1

def eigScore {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ε : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ε i * M i j * ε j

noncomputable def orthantProbability {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (ε : Fin n → ℝ) : ENNReal :=
  normalProduct m {z | ∀ i : Fin n, 0 ≤ ε i * (A.mulVec z) i}

/-- The asker's general orthant monotonicity conjecture, using an algebraically equivalent
comparison of the high-eigenvalue projection norms. -/
theorem main :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (hi lo : ℝ),
      hasTwoEigenvalues (gram A) hi lo →
      ∀ (ε η : Fin n → ℝ), isSign ε → isSign η →
        eigScore (gram A) ε < eigScore (gram A) η →
        orthantProbability A ε ≤ orthantProbability A η := by
  sorry

end OMA.S_mo_356787
