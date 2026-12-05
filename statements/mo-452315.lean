import Mathlib
/-! # Are the integer points of a simple linear algebraic group 2-generated?
https://mathoverflow.net/questions/452315

Use the special orthogonal group of a positive definite rational form in dimension five
(type B₂), over the totally real field ℚ. We describe all its integral points and the
obstruction to generation in their sign coordinates. -/
namespace OMA.S_mo_452315
abbrev I := Fin 5
def D : Matrix I I ℤ := Matrix.diagonal fun i => 10 + (i.val : ℤ)
def signMat (s : I → ZMod 2) : Matrix I I ℤ := Matrix.diagonal fun i => if s i = 0 then 1 else -1
def evenSign (s : I → ZMod 2) : Prop := (∑ i, s i) = 0
theorem main : (∀ A : Matrix I I ℤ, (A.transpose * D * A = D ∧ A.det = 1) ↔
    ∃ s, evenSign s ∧ A = signMat s) ∧
    (∀ s t, signMat (s+t) = signMat s * signMat t) ∧
    (∀ s t, evenSign s → evenSign t → ∃ u, evenSign u ∧ u ≠ 0 ∧ u ≠ s ∧ u ≠ t ∧ u ≠ s+t) := by sorry
end OMA.S_mo_452315
