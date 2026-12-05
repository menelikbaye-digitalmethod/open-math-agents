import Mathlib

/-!
# Two projective involutions over the complex numbers
The question discusses expressing the class of [[0,1],[-1,a]] as a product
of two involutions in PSL₂. For complex a, the matrices below each have
determinant 1 and square to -I, and their product is the indicated matrix.
Thus their classes are involutions in the projective quotient.

Source: https://mathoverflow.net/questions/407341
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_407341

def S (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; a*Complex.I, -Complex.I]
def T : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]

theorem main : ∀ a : ℂ, (S a).det = 1 ∧ T.det = 1 ∧
    S a * S a = -1 ∧ T*T = -1 ∧ S a * T = !![0, 1; -1, a] := by sorry

end OMA.S_mo_407341