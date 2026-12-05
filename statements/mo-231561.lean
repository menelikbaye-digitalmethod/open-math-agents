import Mathlib

/-!
# The quadratic equation behind the q=3 case

For a field of characteristic different from 2, −3 is a square exactly
when X²+X+1 has a root: use u=2v+1 and v=(u−1)/2. This is an
algebraic step toward the q=3 case discussed in the question. It does not
formalize splitting in the ray class field or the reciprocity statement.

Source: https://mathoverflow.net/questions/231561
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_231561

theorem main : ∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
    ((∃ u : K, u^2 = -3) ↔ ∃ v : K, v^2+v+1 = 0) := by sorry

end OMA.S_mo_231561