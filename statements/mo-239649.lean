import Mathlib

/-!
For a rational map φ=f/g in the affine chart g≠0, the squared chordal
distance from φ(z) to z equals the homogeneous expression with numerator
|f−zg|². This rewrites the integrand in the question in terms of the
fixed-point polynomial f−zg, before attempting the integral.

Source: https://mathoverflow.net/questions/239649
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239649

theorem main : ∀ (f g z : ℂ), g ≠ 0 →
    Complex.normSq (f / g - z) /
      ((1 + Complex.normSq (f / g)) * (1 + Complex.normSq z)) =
    Complex.normSq (f - z*g) /
      ((Complex.normSq f + Complex.normSq g) * (1 + Complex.normSq z)) := by sorry

end OMA.S_mo_239649