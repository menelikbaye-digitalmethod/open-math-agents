import Mathlib

/-!
# Three rational sections of the given hyperelliptic family

Source: https://math.stackexchange.com/questions/5109464
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The three displayed sections satisfy the curve equation wherever the
respective denominators are nonzero. Squaring the y-coordinates removes
the choice of sign.
-/

namespace OMA.S_mse_5109464

def parameter (t : ℚ) : ℚ :=
  (t^2+2*t-1)/(t^2+1)

def onCurve (t x y : ℚ) : Prop :=
  let a := parameter t
  (x^2+2*a*x-(a^2+4))*(a^2*x^2-2*a*x+(2-a^2))*((2-a^2)*x^2+4*a*x-8) = y^2

theorem main : ∀ (t : ℚ),
    (t^2+2*t-1 ≠ 0 →
      onCurve t ((t^2+2*t+3)*(3*t^2-2*t+1)/(2*(t^2+1)*(t^2+2*t-1)))
        ((t^2-2*t-1)^7/(8*(t^2+1)^5*(t^2+2*t-1)^2))) ∧
    (t ≠ 1 →
      onCurve t ((t^2-2*t+3)/(2*(t-1)))
        ((t^2-2*t-1)^3*(t^2+2*t-1)^2/(8*(t-1)^3*(t^2+1)^2))) ∧
    (t ≠ 0 → t ≠ -1 →
      onCurve t ((3*t^2+2*t+1)/(2*t*(t+1)))
        ((t^2-2*t-1)^3*(t^2+2*t-1)^2/(8*t^3*(1+t)^3*(t^2+1)^2))) := by
  sorry

end OMA.S_mse_5109464
