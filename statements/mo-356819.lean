import Mathlib

/-!
# Powers of an upper triangular 2×2 matrix

For the two-dimensional case of the matrix-power question, let
M = [[a,c],[0,b]]. Over any residue ring ℤ/pℤ, its kth power satisfies
(Mᵏ)₁₁ = aᵏ and (a-b)(Mᵏ)₁₂ = c(aᵏ-bᵏ). When a-b is invertible this
identity gives the desired off-diagonal entry using two scalar powers.
It does not cover the repeated-diagonal case by division.

Source: https://mathoverflow.net/questions/356819
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_356819

def upper (p : ℕ) (a b c : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := ![![a,c],![0,b]]

theorem main : ∀ (p k : ℕ) (a b c : ZMod p),
    (upper p a b c ^ k) 0 0 = a ^ k ∧
    (a-b) * (upper p a b c ^ k) 0 1 = c * (a ^ k-b ^ k) := by sorry

end OMA.S_mo_356819