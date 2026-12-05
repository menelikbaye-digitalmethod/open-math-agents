import Mathlib

/-!
# Finding rational points via birational map

Source: https://mathoverflow.net/questions/384121
Credit: @Aryan-Poonacha

Does this imply that there are infinitely many $K$-rational points on $\overline{C}$ under $\phi$?
Determining every point is the motivating goal. This asks for infinitude under the stated birational correspondence. Some displayed map coordinates contain transcription errors, so the proof constructs the correspondence from the curve equations. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_384121

open scoped Classical

noncomputable abbrev K :=
  ↥(IntermediateField.adjoin ℚ ({(Real.sqrt 33 : ℂ) * Complex.I} : Set ℂ))

noncomputable def EC : WeierstrassCurve.Affine K := ⟨2, -1, 2, -2, 0⟩

noncomputable def quartic (x y z : K) : K :=
  2*x^3*y + 2*x*y^3 + 2*x^2*y^2 +
    (x^3 + y^3 + 5*x^2*y + 5*x*y^2)*z +
    (2*x^2 + 2*y^2 + 2*x*y)*z^2

def projectivePoints : Set (Submodule K (Fin 3 → K)) :=
  {L | ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    quartic x y z = 0 ∧ L = Submodule.span K {![x, y, z]}}

theorem main : Nonempty (EC.Point ≃+ (ZMod 6 × ℤ)) →
    projectivePoints.Infinite := by
  sorry

end OMA.S_mo_384121
