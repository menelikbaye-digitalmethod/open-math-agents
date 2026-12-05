import Mathlib

/-!
# The pointwise convexity term behind the integral inequality
The question asks how convexity is used in an integration-by-parts
inequality. In one dimension, the chain and product rules produce the
pointwise comparison below, provided the test function φ is nonnegative
and p'' is nonnegative. The extra term is φ p'' (u')².

Source: https://mathoverflow.net/questions/331213
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_331213

theorem main : ∀ (p₁ p₂ u₁ φ φ₁ : ℝ), 0 ≤ φ → 0 ≤ p₂ →
    p₁*u₁*φ₁ ≤ u₁*(φ₁*p₁+φ*p₂*u₁) := by sorry

end OMA.S_mo_331213