import Mathlib

open scoped BigOperators
open Matrix

namespace OMA.S_mo_471487

/-- The contribution associated to one of the positive semidefinite matrices. -/
noncomputable def term {n : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (P X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (zᴴ * (X * (P * X + 1)⁻¹) * z) () ()

/-- An affine semidefinite constraint on the matrix variable and one auxiliary variable. -/
noncomputable def constraint {n : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (B X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (B * X * Bᴴ + 1) (B * X * z) ((B * X * z)ᴴ)
    (zᴴ * X * z - Matrix.diagonal (fun _ : Unit => t))

/-- The original feasible set consists of trace-one positive semidefinite matrices. -/
def domain {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1

/-- The semidefinite program preserves the objective hypograph and the entire set of maximizers. -/
theorem main : ∀ (n N : ℕ) (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ), (∀ i, (P i).PosSemidef) →
    ∃ B : Fin N → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, P i = (B i)ᴴ * B i) ∧
      (∀ X, X.PosSemidef → ∀ i, IsUnit (P i * X + 1)) ∧
      (∀ X (t : Fin N → ℝ), X.PosSemidef →
        ((∀ i, (constraint z (B i) X (t i)).PosSemidef) ↔
        (∀ i, t i ≤ term z (P i) X))) ∧
      (∀ X, domain X → ∀ v : ℝ,
        (∃ t : Fin N → ℝ,
          (∀ i, (constraint z (B i) X (t i)).PosSemidef) ∧ v ≤ ∑ i, t i) ↔
        v ≤ ∑ i, term z (P i) X) ∧
      (∀ X,
        (domain X ∧ ∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) ↔
        (∃ t : Fin N → ℝ, domain X ∧
          (∀ i, (constraint z (B i) X (t i)).PosSemidef) ∧
          ∀ Y (s : Fin N → ℝ), domain Y → (∀ i, (constraint z (B i) Y (s i)).PosSemidef) →
            (∑ i, s i) ≤ ∑ i, t i)) := by
  sorry

end OMA.S_mo_471487
