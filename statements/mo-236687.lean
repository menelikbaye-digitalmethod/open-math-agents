import Mathlib

/-!
Source: https://mathoverflow.net/questions/236687
Formalization: AI-generated with Codex, submitted by @Genbox.

For the standard circle rotation on C, the moment map (x²+y²)/2 has zero
fiber {0}; nonzero points have trivial stabilizer, while −1 fixes 0. The
last assertion verifies the moment-map differential against the infinitesimal
rotation (y,−x) for the standard symplectic form. No quotient space is built.
-/

namespace OMA.S_mo_236687

theorem main :
    (∀ x y : ℝ, (x^2+y^2)/2 = 0 ↔ x = 0 ∧ y = 0) ∧
    (∀ g z : ℂ, z ≠ 0 → g*z = z → g = 1) ∧
    (∃ g : ℂ, ‖g‖ = 1 ∧ g ≠ 1 ∧ g*0 = 0) ∧
    (∀ x y v w : ℝ, HasDerivAt (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2)
      (x*v+y*w) 0) := by
  sorry

end OMA.S_mo_236687