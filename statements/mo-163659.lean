import Mathlib

namespace OMA.S_mo_163659

def entrySquares {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

noncomputable def frobeniusNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (entrySquares A)

def minorSquares {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (A.submatrix j.succAbove i.succAbove).det ^ 2

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    A.det = 1 → ∀ x C : ℝ,
      ((frobeniusNorm A < x ∧ frobeniusNorm A⁻¹ < x) ↔
        0 < x ∧ max (entrySquares A) (minorSquares A) < x ^ 2) ∧
      ((frobeniusNorm A⁻¹ ≤ C * frobeniusNorm A) ↔
        0 ≤ C * frobeniusNorm A ∧ minorSquares A ≤ C ^ 2 * entrySquares A) := by
  sorry

end OMA.S_mo_163659
