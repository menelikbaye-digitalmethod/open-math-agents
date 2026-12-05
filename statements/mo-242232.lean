import Mathlib
/-! # Adjoint of U_p and Atkin-Lehner theory
https://mathoverflow.net/questions/242232 -/
namespace OMA.S_mo_242232
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def G (N : ℕ) : Set Mat := {A | A.det = 1 ∧ (N : ℤ) ∣ A 1 0}
def B (p m : ℕ) : Mat := !![(p : ℤ), -(m : ℤ); 0, 1]
def cos (N : ℕ) (A : Mat) : Set Mat := {X | ∃ g ∈ G N, g * A = X}
theorem main : ∀ N p : ℕ, 0 < N → p.Prime → p ∣ N →
 (∀ m < p, cos N (B p m) = cos N (B p 0)) ∧
 (∃ X : Mat, (∃ g ∈ G N, ∃ h ∈ G N, X = g * B p 0 * h) ∧
   ∀ m < p, X ∉ cos N (B p m)) := by sorry
end OMA.S_mo_242232
