import Mathlib

/-!
# Non-singularity of a series of matrices

Source: https://mathoverflow.net/questions/287414

Formalisation notes.
* A1, A2 are real n-by-n matrices, Schur stable: every complex root of the
  characteristic polynomial (every complex eigenvalue) has modulus < 1.
* B1, B2 are real n-by-m matrices of full column rank (rank m). The question
  puts no restriction on m beyond this, so m = n is allowed.
* The reachability matrix [B | AB | ... | A^(n-1) B] is encoded as the
  n-by-(n*m) matrix with columns indexed by pairs (k, j), k < n, j < m, whose
  (k, j) column is the j-th column of A^k B; it is assumed to have rank n.
* The series is the topological sum (tsum) of the matrices
  A1^k B1 B2^T (A2^T)^k over k in the natural numbers (it converges under
  Schur stability), and non-singular means nonzero determinant.
* We formalise the first question (can we conclude non-singularity?) as the
  universal claim. The follow-up request for sufficient conditions is left out.
-/

namespace OMA.S_mo_287414

open Matrix

/-- Schur stability: all complex eigenvalues lie strictly inside the unit circle. -/
def SchurStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z → ‖z‖ < 1

/-- The reachability matrix [B | AB | ... | A^(n-1) B]. -/
def reach {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n × Fin m) ℝ :=
  Matrix.of fun i p => (A ^ (p.1 : ℕ) * B) i p.2

theorem main : ∀ (n m : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (B₁ B₂ : Matrix (Fin n) (Fin m) ℝ),
    SchurStable A₁ → SchurStable A₂ →
    B₁.rank = m → B₂.rank = m →
    (reach A₁ B₁).rank = n → (reach A₂ B₂).rank = n →
    (∑' k : ℕ, A₁ ^ k * B₁ * B₂ᵀ * (A₂ᵀ) ^ k).det ≠ 0 := by
  sorry

end OMA.S_mo_287414
