import Mathlib

/-!
# Eigenvectors for the smallest tridiagonal matrix

For n = 1, the matrix in the question is [[0, ia], [ib, 0]]. If a ≠ 0
and lam² = -ab, then (ia, lam) is a nonzero eigenvector with eigenvalue lam.
This handles the 2×2 case and does not claim the general spectrum.

Source: https://mathoverflow.net/questions/270860
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_270860

def M (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I * a; Complex.I * b, 0]

theorem main : ∀ a b : ℝ, a ≠ 0 → ∀ lam : ℂ, lam ^ 2 = -(a : ℂ) * b →
    let v : Fin 2 → ℂ := ![Complex.I * a, lam]
    v ≠ 0 ∧ (M a b).mulVec v = lam • v := by sorry

end OMA.S_mo_270860