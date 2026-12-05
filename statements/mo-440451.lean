import Mathlib

/-!
# An embedding of the integer path
As an explicit case of the question, the infinite path with vertex set ℤ and
edges between consecutive integers embeds in the real line by n ↦ n. Distinct
vertices are separated by more than 1/2 and every edge has length 1.

Source: https://mathoverflow.net/questions/440451
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_440451

theorem main : (∀ a b : ℤ, a ≠ b → (1/2 : ℝ) < |(a : ℝ) - (b : ℝ)|) ∧
    (∀ a : ℤ, |((a+1 : ℤ) : ℝ) - (a : ℝ)| = 1) := by sorry

end OMA.S_mo_440451