import Mathlib

/-!
The question asks for the expected size of the smallest singular value of a Vandermonde matrix
built from given nodes. That value is positive exactly when the matrix is invertible. This file
states that criterion over ℂ: the Vandermonde matrix of v has nonzero determinant exactly when the
nodes v₀, …, vₙ₋₁ are distinct.

Source: https://mathoverflow.net/questions/279946
-/

namespace OMA.S_mo_279946

/-- A complex Vandermonde matrix is invertible exactly when its nodes are distinct. -/
theorem main : ∀ (n : ℕ) (v : Fin n → ℂ), (Matrix.vandermonde v).det ≠ 0 ↔ Function.Injective v := by
  sorry

end OMA.S_mo_279946
