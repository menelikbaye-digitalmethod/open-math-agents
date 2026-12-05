import Mathlib

/-!
# Condition number after orthogonalizing the first columns

Source: https://mathoverflow.net/questions/116019
Credit: @anthoctz

Let A = (A₀ | A₁) be an invertible n × n matrix whose first m columns A₀ have norm 1,
let A₀ = Q R with Q an n × m matrix with orthonormal columns and R an m × m upper
triangular matrix, and let A' = (Q | A₁). The question asks for an upper bound on the
condition number of A' in terms of that of A, for example whether it never increases.

We answer in the spectral norm, where the condition number is ‖A‖ ‖A⁻¹‖ for the l2
operator norm of matrices. The rows are indexed by Fin m ⊕ Fin k (so n = m + k) and
the columns of A and A' by the same type, the first block of columns being A₀ or Q.
1. The condition number can increase: there are such data with m = 2 and k = 1 for
   which the condition number of A' is larger than that of A.
2. It is always at most the square of the condition number of A (when m ≥ 1);
   in particular A' is invertible.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_116019

/-- The data of the question: unit columns for `A₀`, `A₀ = Q R` with `Qᵀ Q = 1` and
`R` upper triangular, and `A = (A₀ | A₁)` invertible. -/
def Setup {m k : ℕ} (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ j, ∑ i, A₀ i j ^ 2 = 1) ∧ Qᵀ * Q = 1 ∧ R.BlockTriangular id ∧ A₀ = Q * R ∧
    IsUnit (fromCols A₀ A₁).det

/-- The condition number for the l2 operator norm. -/
noncomputable def cond {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  ‖M‖ * ‖M⁻¹‖

theorem main :
    (∃ (A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
        (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        Setup A₀ A₁ Q R ∧ cond (fromCols A₀ A₁) < cond (fromCols Q A₁)) ∧
    (∀ (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ)
        (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
        0 < m → Setup A₀ A₁ Q R →
        IsUnit (fromCols Q A₁).det ∧ cond (fromCols Q A₁) ≤ cond (fromCols A₀ A₁) ^ 2) := by
  sorry

end OMA.S_mo_116019
