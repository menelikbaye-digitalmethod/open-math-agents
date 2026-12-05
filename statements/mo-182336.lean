import Mathlib
/-! # Uniform bounds of number of integral points on affine varieties
https://mathoverflow.net/questions/182336 -/
namespace OMA.S_mo_182336
open Matrix
abbrev Points (d : ℕ) (k : ℤ) (T : ℝ) := {A : Matrix (Fin d) (Fin d) ℤ // A.det = k ∧ ∑ i, ∑ j, (A i j : ℝ)^2 ≤ T^2}
theorem main : ∀ (d : ℕ), 0 < d → ∀ (k : ℤ), k ≠ 0 → ∀ (T : ℝ), 0 ≤ T → Finite (Points d k T) ∧ Nat.card (Points d k T) ≤ d * (2 * ⌊T⌋₊ + 1)^(d^2-1) := by sorry
end OMA.S_mo_182336
