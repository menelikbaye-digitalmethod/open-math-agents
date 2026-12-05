import Mathlib

/-!
For the extension R ⊂ C in the question, the two relative radicals differ:
i belongs to the first one, while the second one is {0}. Thus the inclusion
between them can be strict, even for an extension of fields.

Source: https://mathoverflow.net/questions/235203
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235203

theorem main :
    (∀ a : ℝ, IsUnit (1 + (a : ℂ) * Complex.I)) ∧
    (∀ z : ℂ, (∀ (a : ℝ) (u : ℂ), IsUnit u → IsUnit (u + (a : ℂ) * z)) ↔ z = 0) := by sorry

end OMA.S_mo_235203