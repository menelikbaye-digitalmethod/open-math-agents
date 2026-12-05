import Mathlib

/-!
# A generically full-rank system with an exceptional component

For L=diag(x,x), the determinant is x², so L is invertible whenever x≠0,
but L(y,z)=0 holds either on x=0 or on y=z=0. This example shows why generic
full rank alone does not eliminate exceptional components in the question.
The formal statement gives the equations, not a formal dimension calculation.

Source: https://mathoverflow.net/questions/328600
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_328600

open Matrix

theorem main : ∀ x y z : ℂ,
  (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det = x^2 ∧
  (x ≠ 0 → (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0) ∧
  ((x*y=0 ∧ x*z=0) ↔ x=0 ∨ (y=0 ∧ z=0)) := by sorry

end OMA.S_mo_328600