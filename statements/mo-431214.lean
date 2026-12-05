import Mathlib

/-!
# Trapezoid error for a quadratic in one dimension
The question asks how the simplex trapezoid error depends on volume and
derivatives. For a one-dimensional simplex and f(x)=a x²+b x+c, the signed
error integral minus trapezoid approximation is -a(u-l)³/6.

Source: https://mathoverflow.net/questions/431214
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_431214

theorem main : ∀ a b c l u : ℝ,
    (∫ x in l..u, (a*x^2+b*x+c)) -
      (u-l)*((a*l^2+b*l+c)+(a*u^2+b*u+c))/2 = -a*(u-l)^3/6 := by sorry

end OMA.S_mo_431214