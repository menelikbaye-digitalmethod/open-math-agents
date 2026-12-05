import Mathlib

/-!
The quadratic-twist isomorphism stated in the question has the explicit
coordinate change (x,y) ↦ (r²x,r³y), where r² = p. For r ≠ 0 this change
preserves the two displayed curve equations in both directions, over any
field containing r.

Source: https://mathoverflow.net/questions/228147
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_228147

theorem main : ∀ (K : Type) [Field K] (r b c x y : K), r ≠ 0 →
    ((r ^ 3 * y) ^ 2 = (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c ↔
      y ^ 2 = x ^ 3 + b * x + c) := by sorry

end OMA.S_mo_228147