import Mathlib

/-!
Source: https://mathoverflow.net/questions/289993
Formalization: AI-generated with Codex, submitted by @Genbox.

A fixed nondegenerate Hessian at the critical point does not by itself
provide a uniform Morse-coordinate box. For every ε>0 the polynomial
x²−a x³ has Hessian 2 at 0 but has another critical point in (0,ε).
The derivative calculations are formalized; the obstruction to a
Morse-coordinate diffeomorphism is not separately formalized.
-/
namespace OMA.S_mo_289993

theorem main : ∀ (ε : ℝ) (hε : 0 < ε),
    ∃ a x : ℝ, 0 < x ∧ x < ε ∧
      HasDerivAt (fun z : ℝ => z^2-a*z^3) 0 0 ∧
      HasDerivAt (fun z : ℝ => z^2-a*z^3) 0 x ∧
      HasDerivAt (fun z : ℝ => 2*z-3*a*z^2) 2 0 := by
  sorry

end OMA.S_mo_289993
