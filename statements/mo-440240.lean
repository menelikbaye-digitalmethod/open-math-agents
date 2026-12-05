import Mathlib

/-!
# A two-function missing-column Wronskian
MathOverflow question 440240 asks for formulas for Wronskians with a derivative
column omitted. For n = 2 and the first derivative column omitted, the resulting
Wronskian is the derivative of the ordinary Wronskian. We assume the needed
pointwise derivatives exist.

Source: https://mathoverflow.net/questions/440240
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_440240

theorem main : ∀ (f g : ℝ → ℝ) (x f1 f2 g1 g2 : ℝ),
    HasDerivAt f f1 x → HasDerivAt (deriv f) f2 x →
    HasDerivAt g g1 x → HasDerivAt (deriv g) g2 x →
    HasDerivAt (fun t => f t * deriv g t - g t * deriv f t)
      (f x * g2 - g x * f2) x := by sorry

end OMA.S_mo_440240