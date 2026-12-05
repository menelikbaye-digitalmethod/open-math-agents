import Mathlib

/-! # Group algebra representations that preserve involution
https://mathoverflow.net/questions/491712

Counterexample in split coordinates for the real group algebra of C₂. The
Fourier basis description sends the group basis 1,s to (1,1),(1,-1).
The canonical star is the identity since s is its own inverse. The module
is two copies of the sign character, so the multiplicity division algebra
is the second real factor, with identity involution. We express adjoints
by their Gram matrix equation, without choosing an adjoint operator.
-/
namespace OMA.S_mo_491712
abbrev A := ℝ × ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def gen : A := (1,-1)
noncomputable def action (a : A) : M := a.2 • 1
noncomputable def gram : M := !![0,1;1,0]
def commutes (X : M) : Prop := ∀ a : A, X * action a = action a * X

theorem main : gen * gen = 1 ∧ (∀ a : A, ∃ r t : ℝ, a = r • (1 : A) + t • gen) ∧
    (∀ a : A, a * a = 0 → a = 0) ∧ gram.transpose = gram ∧ gram.det ≠ 0 ∧
    (action gen).transpose * gram * action gen = gram ∧ (∀ X : M, commutes X) ∧
    ¬ ∃ f : M ≃ₐ[ℝ] M, ∀ X Y : M, Y.transpose * gram = gram * X → f Y = (f X).transpose := by sorry
end OMA.S_mo_491712
