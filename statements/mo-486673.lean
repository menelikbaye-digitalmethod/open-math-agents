import Mathlib

/-!
# Gram matrices with dominant diagonal coefficients after Laplacian regularization

Source: https://mathoverflow.net/questions/486673
Credit: @Air-crypto

For a fixed graph Laplacian A, choose a square factor H with A = Hᵀ H.
The admissible Gram matrices are parametrized by Y satisfying linear
entry inequalities and the matrix inequalities Y ≥ 0 and I - H Y Hᵀ > 0.
The criterion applies to rectangular X and includes singular Gram matrices.
-/
namespace OMA.S_mo_486673
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Laplacian {n : ℕ} (A : Mat n) : Prop :=
  A.IsSymm ∧ (∀ i, 0 < A i i) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧
    ∀ i, ∑ j, A i j = 0

def diagonalMax {n : ℕ} (Y : Mat n) : Prop := ∀ i j, Y i j ≤ Y i i

noncomputable def generate {n : ℕ} (H Y : Mat n) : Mat n :=
  Y + Y * H.transpose * (1 - H * Y * H.transpose)⁻¹ * H * Y

theorem main : ∀ (n : ℕ) (A : Mat n), Laplacian A →
    ∃ H : Mat n, H.transpose * H = A ∧
      ∀ (m : ℕ) (X : Matrix (Fin m) (Fin n) ℝ),
        let B := X.transpose * X
        diagonalMax ((1 + B * A)⁻¹ * B) ↔
          ∃ Y : Mat n, Y.PosSemidef ∧ (1 - H * Y * H.transpose).PosDef ∧
            diagonalMax Y ∧ generate H Y = B := by
  sorry

end OMA.S_mo_486673
