import Mathlib

/-!
# A parametrization of stable matrices

Source: https://mathoverflow.net/questions/310979

Credit: Sudharsan Rajendiran

Let `A` be a real `n × n` diagonalizable matrix with real, strictly negative eigenvalues and
`tr A = -1`. The asker asks whether every such `A` can be written as
`A = T (blockdiag(D₁, 0) + S · blockdiag(-I_r, D₂)) Tᵀ` with `T` orthogonal, `S` skew-symmetric,
`1 ≤ r ≤ n`, and `D₁` (size `r`), `D₂` (size `n - r`) diagonal with strictly negative entries.
The asker proves it for `n = 2` (and when `A + Aᵀ` is negative definite) and argues by a
degrees-of-freedom count that it could be valid in general; we state the affirmative answer.

Formalization conventions.
* Diagonalizable with real strictly negative eigenvalues: `A = P D P⁻¹` for an invertible real
  `P` and a real diagonal `D` with strictly negative diagonal entries.
* The blocks are realized on `Fin n`: indices `i` with `i < r` form the first block. A single
  vector `e` with strictly negative entries supplies the diagonal of `D₁` (on `i < r`) and of
  `D₂` (on `i ≥ r`). The parameter `r` may depend on `A`.
-/

namespace OMA.S_mo_310979

open Matrix

/-- `blockdiag(D₁, 0)` with `D₁ = diag(e i)_{i < r}`. -/
def blk1 (n r : ℕ) (e : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if (i : ℕ) < r then e i else 0)

/-- `blockdiag(-I_r, D₂)` with `D₂ = diag(e i)_{i ≥ r}`. -/
def blk2 (n r : ℕ) (e : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if (i : ℕ) < r then -1 else e i)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit P ∧ (∀ i, d i < 0) ∧
      A = P * Matrix.diagonal d * P⁻¹) →
    Matrix.trace A = -1 →
    ∃ (r : ℕ) (T S : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ),
      1 ≤ r ∧ r ≤ n ∧ T.transpose * T = 1 ∧ S.transpose = -S ∧ (∀ i, e i < 0) ∧
      A = T * (blk1 n r e + S * blk2 n r e) * T.transpose := by
  sorry

end OMA.S_mo_310979
