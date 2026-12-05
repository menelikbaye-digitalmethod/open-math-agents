import Mathlib

/-!
# The special fiber of a deformed hypersurface

Source: https://mathoverflow.net/questions/279514

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

After cancelling the common factor z in the numerator, the question's
hypersurface has the polynomial equation F=0 below. Its z=0 slice is the
line 2x-3y=1, and the x-derivative of F on that slice is always 2, for
every deformation parameter a. Thus this calculation checks the
Jacobian nonvanishing along that slice. It does not prove smoothness
elsewhere or contractibility.
-/
namespace OMA.S_mo_279514

def F (a x y z : ℂ) : ℂ :=
  2*x-3*y + z*(x^2-3*y^2) - z^2*y^3 + a*x*y*z - 1

theorem main : ∀ (a x y z : ℂ),
    z*(F a x y z+1) = (x*z+1)^2-(y*z+1)^3+a*x*y*z^2 ∧
    (F a x y 0 = 0 ↔ 2*x-3*y = 1) ∧
    deriv (fun v : ℂ => F a v y 0) x = 2 := by
  sorry
end OMA.S_mo_279514