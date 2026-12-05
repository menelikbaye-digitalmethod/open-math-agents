import Mathlib

/-! Source: https://mathoverflow.net/questions/259965 -/

namespace OMA.S_mo_259965

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The largest singular value differs from the largest absolute symmetric-part
eigenvalue by at most the square root of the skew trace parameter. -/
theorem main : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ),
    (Nᵀ * N).trace = 1 →
    let S := (1 / 2 : ℝ) • (N + Nᵀ)
    let T := (1 / 2 : ℝ) • (N - Nᵀ)
    let ω := -(T * T).trace
    ‖S‖ ≤ ‖N‖ ∧ ‖N‖ ≤ ‖S‖ + Real.sqrt ω := by sorry

end OMA.S_mo_259965
