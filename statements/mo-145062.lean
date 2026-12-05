import Mathlib

/-!
The question asks for a better numerical method to diagonalize a Vandermonde-like matrix. This file
states the classical closed form that governs such matrices, the Vandermonde determinant:
det(v_i^j) = ∏_{i < j} (v_j − v_i).

Source: https://mathoverflow.net/questions/145062
-/

namespace OMA.S_mo_145062

/-- The Vandermonde determinant. -/
theorem main : ∀ (n : ℕ) (v : Fin n → ℝ),
    (Matrix.vandermonde v).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  sorry

end OMA.S_mo_145062
