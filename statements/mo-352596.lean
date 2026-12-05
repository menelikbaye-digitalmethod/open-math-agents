import Mathlib

/-!
# The two-frequency case of a trigonometric identity
The question asks whether the displayed trigonometric identity forces at
most one nonzero coefficient. If only frequencies 1 and 2 may occur, the
identity holds for every real x exactly when a = 0 or b = 0.

Source: https://mathoverflow.net/questions/352596
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_352596

theorem main : ∀ a b : ℝ,
    (∀ x : ℝ, (a*Real.sin x+(b/2)*Real.sin (2*x)) *
      (a*Real.cos x+2*b*Real.cos (2*x)) =
      (a*Real.sin x+b*Real.sin (2*x)) *
      (a*Real.cos x+b*Real.cos (2*x))) ↔ a=0 ∨ b=0 := by sorry

end OMA.S_mo_352596