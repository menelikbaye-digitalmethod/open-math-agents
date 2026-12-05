import Mathlib

/-! Source: https://mathoverflow.net/questions/353129 -/

namespace OMA.S_mo_353129

open Matrix
open scoped BigOperators

/-- Left factor of the entrywise square, obtained from the singular values and left vectors. -/
def leftFactor {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n × Fin n) ℝ :=
  fun i p => (U i p.1 * d p.1) * (U i p.2 * d p.2)

/-- Right factor of the entrywise square, obtained from the right singular vectors. -/
def rightFactor {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n) ℝ :=
  fun p j => V j p.1 * V j p.2

/-- Eigenvectors of the entrywise square from the factors of a singular value decomposition. -/
theorem main : ∀ {n : ℕ} (X U V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
    X = U * Matrix.diagonal d * V.transpose →
    let Y : Matrix (Fin n) (Fin n) ℝ := fun i j => X i j ^ 2
    let A := leftFactor U d
    let B := rightFactor V
    (∀ (l : ℝ) (x : Fin n → ℝ),
      Y *ᵥ x = l • x ↔ A *ᵥ (B *ᵥ x) = l • x) ∧
    (∀ (l : ℝ), l ≠ 0 → ∀ (x : Fin n → ℝ),
      (x ≠ 0 ∧ Y *ᵥ x = l • x) ↔
        ∃ z : Fin n × Fin n → ℝ,
          z ≠ 0 ∧ (B * A) *ᵥ z = l • z ∧ x = l⁻¹ • (A *ᵥ z)) := by sorry

end OMA.S_mo_353129
