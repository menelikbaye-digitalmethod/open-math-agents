import Mathlib

/-! The two-element group has the fixed-point property on every nonempty compact interval in the real line: an affine involution preserving the interval fixes the midpoint of any point and its image. This is one special case of the affine-action question.
Source: https://mathoverflow.net/questions/309672
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_309672
theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b →
  (∀ x ∈ Set.Icc a b, f x ∈ Set.Icc a b) →
  (∀ x ∈ Set.Icc a b, f (f x) = x) →
  (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f ((x + y) / 2) = (f x + f y) / 2) →
  ∃ y ∈ Set.Icc a b, f y = y := by sorry
end OMA.S_mo_309672