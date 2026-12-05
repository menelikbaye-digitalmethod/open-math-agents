import Mathlib

/-!
# The sharp two-dimensional plus-or-minus bound
The question asserts that the unit ball has the stated plus-or-minus
property with scale √2. In dimension two, squared norms show this bound,
and the orthogonal unit vectors (1,0) and (0,1) show it is sharp.

Source: https://mathoverflow.net/questions/214871
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_214871

theorem main : (∀ x₁ x₂ y₁ y₂ : ℝ, x₁^2+x₂^2 ≤ 1 → y₁^2+y₂^2 ≤ 1 →
    (x₁+y₁)^2+(x₂+y₂)^2 ≤ 2 ∨ (x₁-y₁)^2+(x₂-y₂)^2 ≤ 2) ∧
    (∀ m : ℝ, m < 2 → ¬ ((1+0:ℝ)^2+(0+1)^2 ≤ m ∨ (1-0:ℝ)^2+(0-1)^2 ≤ m)) := by sorry

end OMA.S_mo_214871