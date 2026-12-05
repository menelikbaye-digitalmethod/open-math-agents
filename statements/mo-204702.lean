import Mathlib

/-!
# The zero-function exponential sum counts points

The question asks how its exponential sum generalizes cardinality. When the
function in the exponent vanishes at every point, every exponential term is 1;
we verify that the finite sum is the cardinality of the point set.

Source: https://mathoverflow.net/questions/204702
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_204702

theorem main : ∀ (α : Type) [Fintype α] (f : α → ℂ) (p : ℕ),
    (∀ x, f x = 0) →
    (∑ x : α, Complex.exp ((2 * Real.pi * Complex.I / (p : ℂ)) * f x)) =
      (Fintype.card α : ℂ) := by sorry

end OMA.S_mo_204702