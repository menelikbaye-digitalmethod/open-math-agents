import Mathlib
/-! # Cartan decomposition for upper triangular matrices
https://mathoverflow.net/questions/84949

Can entry norms determine the Cartan double coset? It suffices to test the proposed criterion on integral matrices nonsingular over the fraction field. For these, membership in the same double coset is exactly integral left-right equivalence (the integer ring embeds in its field).
-/
namespace OMA.S_mo_84949
open Matrix
 theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n → ∀ A B : Matrix (Fin n) (Fin n) ℤ_[p], A.det ≠ 0 → B.det ≠ 0 → A.BlockTriangular id → B.BlockTriangular id → (∀ i j, ‖A i j‖ = ‖B i j‖) → ∃ U V : GL (Fin n) ℤ_[p], B = U.val * A * V.val := by sorry
end OMA.S_mo_84949
