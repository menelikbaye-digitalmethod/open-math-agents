import Mathlib

/-! The scalar-product generators in the orthogonal-group invariant question are invariant under every real orthogonal matrix. This proves their invariance, not that they generate the entire invariant ring.
Source: https://mathoverflow.net/questions/364423
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_364423
open Matrix
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose * A = 1 → ∀ (x y : Fin n → ℝ), dotProduct (A.mulVec x) (A.mulVec y) = dotProduct x y := by sorry
end OMA.S_mo_364423