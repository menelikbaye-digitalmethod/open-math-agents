import Mathlib

/-!
# The degree-six transpose-odd invariant is a Krylov determinant

Source: https://arxiv.org/html/2609.35923 (Theorem 2.3 and its eigenframe formula)
-/

open Matrix

namespace OMA.S_arxiv_2609_35923

def crossMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

noncomputable def deltaSix (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  trace (B * B * Bᵀ * B * Bᵀ * Bᵀ) - trace (Bᵀ * Bᵀ * B * Bᵀ * B * B)

noncomputable def krylov (S : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (of ![v, S *ᵥ v, S *ᵥ (S *ᵥ v)])ᵀ

/-- The trace invariant equals minus the determinant of the self-commutator
and minus sixteen times the Krylov determinant. In a diagonal frame the latter
determinant factors into the components of the axial vector and a Vandermonde. -/
theorem main :
    (∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ), Sᵀ = S →
      let B := S + crossMatrix v
      deltaSix B = -(B * Bᵀ - Bᵀ * B).det ∧
      deltaSix B = -16 * (krylov S v).det) ∧
    (∀ (s v : Fin 3 → ℝ), (krylov (diagonal s) v).det =
      v 0 * v 1 * v 2 * ((s 1 - s 0) * (s 2 - s 0) * (s 2 - s 1))) := by
  sorry

end OMA.S_arxiv_2609_35923
