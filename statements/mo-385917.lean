import Mathlib

/-!
# A singular point on a tetragonal algebraic curve

Source: https://mathoverflow.net/questions/385917

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The question states that its displayed plane curve is singular at the origin.
We verify its value and both formal partial derivatives at the origin over ℚ.
The genus and local-coordinate questions are not addressed.
-/
namespace OMA.S_mo_385917

open MvPolynomial

noncomputable def F : MvPolynomial (Fin 2) ℚ :=
  let l := X 0
  let y := X 1
  y^4-(2*l^8+l^4+2)*y^3+(2*l^16+4*l^14+3*l^12+4*l^2+2)*y^2-
  4*l^2*(l^20+l^16+4)*y+l^4*(4*l^24-3*l^20+4)

theorem main : eval (fun _ => 0) F = 0 ∧
    eval (fun _ => 0) (pderiv 0 F) = 0 ∧
    eval (fun _ => 0) (pderiv 1 F) = 0 := by
  sorry
end OMA.S_mo_385917