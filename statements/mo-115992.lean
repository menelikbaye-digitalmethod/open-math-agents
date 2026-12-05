import Mathlib

/-!
# A sharp shifted-Legendre integral bound for n = 1, m = 0
The question asks for upper bounds on integrals of shifted Legendre
polynomials. For P₁(t)=2t-1 and m=0, the integral from 0 to x equals
x²-x and its absolute value on [0,1] is at most 1/4, attained at x=1/2.

Source: https://mathoverflow.net/questions/115992
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_115992

theorem main : (∀ x : ℝ, (∫ t in (0:ℝ)..x, (2*t-1)) = x^2-x) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x^2-x| ≤ 1/4) ∧
    |((1:ℝ)/2)^2-1/2| = 1/4 := by sorry

end OMA.S_mo_115992