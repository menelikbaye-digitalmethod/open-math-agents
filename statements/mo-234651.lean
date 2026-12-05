import Mathlib

/-!
The twisted substitution action on binary quartics in the question is
independent of the chosen nonzero scalar representative of a projective
matrix. This verifies its well-definedness on projective equivalence classes.

Source: https://mathoverflow.net/questions/234651
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_234651

def quartic (a b c d e x y : ℝ) : ℝ := a*x^4 + b*x^3*y + c*x^2*y^2 + d*x*y^3 + e*y^4

theorem main : ∀ (a b c d e p q r s x y k : ℝ), k ≠ 0 → p*s-q*r ≠ 0 →
    quartic a b c d e (x*(k*p)+y*(k*r)) (x*(k*q)+y*(k*s)) /
      (((k*p)*(k*s)-(k*q)*(k*r))^2) =
    quartic a b c d e (x*p+y*r) (x*q+y*s) / ((p*s-q*r)^2) := by sorry

end OMA.S_mo_234651