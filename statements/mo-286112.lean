import Mathlib

/-!
# Convexity of a maximum region
The question colors points according to which linear function is largest.
For a fixed color i, the set where function i is at least all the other
functions is convex. This statement permits ties and does not impose the
question's additional positive-orthant restriction.

Source: https://mathoverflow.net/questions/286112
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_286112

theorem main : ∀ (n k : ℕ) (f : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (i : Fin k)
    (x y : Fin n → ℝ) (t : ℝ),
    0 ≤ t → t ≤ 1 → (∀ j, f j x ≤ f i x) → (∀ j, f j y ≤ f i y) →
    ∀ j, f j (t • x + (1-t) • y) ≤ f i (t • x + (1-t) • y) := by sorry

end OMA.S_mo_286112