import Mathlib

/-!
For the complete affine circle R/Z, an affine map x ↦ ax+b descends to a
well-defined self-map exactly when a is an integer. This gives a concrete
one-dimensional instance of the descent issue raised in the question; the
statement concerns descent as a map, without asserting invertibility.

Source: https://mathoverflow.net/questions/235586
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235586

theorem main : ∀ a b : ℝ,
    (∀ x y : ℝ, (∃ n : ℤ, x - y = n) → ∃ n : ℤ, (a * x + b) - (a * y + b) = n) ↔
    (∃ k : ℤ, a = k) := by sorry

end OMA.S_mo_235586