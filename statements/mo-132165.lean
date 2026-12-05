import Mathlib
/-! # Minkowski's convex body theorem for ellipsoids
https://mathoverflow.net/questions/132165

Proposed strict improvement in every dimension for the requested fixed exponent p = 1.
-/
namespace OMA.S_mo_132165
open MeasureTheory
def ball (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}
theorem main : ∀ n : ℕ, 0 < n → ∃ c : ℝ, 0 < c ∧ c < 2^n ∧
 ∀ A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), c ≤ (volume (A '' ball n)).toReal →
 ∃ z : Fin n → ℤ, z ≠ 0 ∧ (fun i => (z i : ℝ)) ∈ A '' ball n := by sorry
end OMA.S_mo_132165
