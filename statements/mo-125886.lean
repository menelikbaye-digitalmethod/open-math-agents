import Mathlib

/-!
Kim Jun-Lee asks for sufficient coefficient constraints. The six coefficients below
are integral, and the two positive integer parameters can vary from edge to edge.
Every individual equation has a real solution for every choice of its first variable.
Source: https://mathoverflow.net/q/125886
-/

namespace OMA.S_mo_125886

def quad (u v : ℤ) (x y : ℝ) : ℝ :=
  x^2 + y^2 - 2*x*y + (u + v : ℤ)*x - (u + v : ℤ)*y + (u*v : ℤ)

theorem main : ∀ (n : ℕ) (u v : Fin (n + 1) → ℤ),
    (∀ i, 0 < u i ∧ 0 < v i) →
    (∀ i (x : ℝ), ∃ y : ℝ, quad (u i) (v i) x y = 0) ∧
    ¬ ∃ x : Fin (n + 1) → ℝ, ∀ i, quad (u i) (v i) (x i) (x (i + 1)) = 0 := by sorry

end OMA.S_mo_125886
