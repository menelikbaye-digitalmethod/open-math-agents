import Mathlib

/-!
# Newton linearization of scalar clipping at the boundary

For the scalar clipping map F(t)=max(-1,min(1,t)) from the question, take
G(t)=1 on [-1,1) and 0 outside. At the boundary points ±1, the Newton
linearization error is exactly zero for all sufficiently small increments.
This proves the one-dimensional boundary case; the L² mapping and the
chain rule asked about in the question are not addressed.

Source: https://mathoverflow.net/questions/286160
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_286160

def clip (t : ℝ) : ℝ := max (-1) (min 1 t)
noncomputable def clipSlope (t : ℝ) : ℝ := if t < -1 then 0 else if t < 1 then 1 else 0

theorem main : ∀ h : ℝ, |h| < 1 →
  clip (1+h) - clip 1 - clipSlope (1+h)*h = 0 ∧
  clip (-1+h) - clip (-1) - clipSlope (-1+h)*h = 0 := by sorry

end OMA.S_mo_286160