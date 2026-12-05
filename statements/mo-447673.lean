import Mathlib

/-!
# Roots of a sum of radicals
For the first function in the question, the special case n = 1 with nonzero
coefficient has exactly one root in its stated domain, namely a₁.

Source: https://mathoverflow.net/questions/447673
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_447673

theorem main : ∀ (a k x : ℝ), k ≠ 0 → a ≤ x →
    (k * Real.sqrt (x - a) = 0 ↔ x = a) := by sorry

end OMA.S_mo_447673