import Mathlib

/-! Source: https://mathoverflow.net/questions/491005 -/

namespace OMA.S_mo_491005

open Matrix
open scoped Matrix.Norms.Operator

/-- A mesh-uniform inverse bound from the scalar gap and the maximum absolute row-sum norm. -/
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a b c d h δ : ℝ),
    0 < h → 0 < δ →
    let X := (A⁻¹ * B).transpose
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (1 + c * d) • 1 - (a * d / h ^ 2) • (X ^ 2) - (b * d / h) • X
    δ + |a * d / h ^ 2| * ‖X‖ ^ 2 + |b * d / h| * ‖X‖ ≤ |1 + c * d| →
      IsUnit L ∧ ‖L⁻¹‖ ≤ 1 / δ := by sorry

end OMA.S_mo_491005
