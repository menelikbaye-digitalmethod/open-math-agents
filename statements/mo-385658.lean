import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_385658

/-- Evaluation of a polynomial matrix at a point in `ℝ^n`. -/
noncomputable def evalMatrix {n s : ℕ}
    (M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  M.map (MvPolynomial.eval x)

/-- A matrix over `ℝ[x₁, ..., xₙ]` is a sum of squares matrix if it equals `A.transpose * A`
for some `r × s` polynomial matrix `A`. -/
def IsMatrixSOS {n s : ℕ} (N : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) (Fin s) (MvPolynomial (Fin n) ℝ)), N = A.transpose * A

/-- MathOverflow 385658: For every `n, s ≥ 1` and every symmetric `s × s` polynomial matrix `M(x)`
over `ℝ[x₁, ..., xₙ]` that is positive definite at every `x ∈ ℝ^n`, does there always exist a
nonzero polynomial `p(x)` making `p(x) M(x)` a sum of squares matrix, and can `p(x)` be chosen
uniformly up to a power `p(x)^k` for all such matrices `M(x)`? -/
theorem main :
    (∀ (n s : ℕ), 0 < n → 0 < s →
      ∀ M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) ℝ),
        M.IsSymm → (∀ x : Fin n → ℝ, (evalMatrix M x).PosDef) →
        ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ IsMatrixSOS (p • M)) ∧
    (∀ (n s : ℕ), 0 < n → 0 < s →
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
        ∀ M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) ℝ),
          M.IsSymm → (∀ x : Fin n → ℝ, (evalMatrix M x).PosDef) →
          ∃ k : ℕ, IsMatrixSOS ((p ^ k) • M)) := by
  sorry

end OMA.S_mo_385658
