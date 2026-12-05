import Mathlib

/-!
# Angular speed after the proposed normalization

For any planar vector field V=(P,Q), at points where x²+y² and yP-xQ are
nonzero, the normalizing factor used in the question makes the standard
angular-velocity expression equal to -1. This algebraic identity applies in
particular to quadratic fields. It does not establish existence of a center
or of closed orbits.

Source: https://mathoverflow.net/questions/279695
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_279695

theorem main : ∀ x y P Q : ℝ, x^2+y^2 ≠ 0 → y*P-x*Q ≠ 0 →
  let c := (x^2+y^2)/(y*P-x*Q)
  (x*(c*Q)-y*(c*P))/(x^2+y^2) = -1 := by sorry

end OMA.S_mo_279695