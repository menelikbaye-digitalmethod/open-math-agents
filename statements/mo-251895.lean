import Mathlib

/-!
# Constant solutions of a homogeneous weak equation

Source: https://mathoverflow.net/questions/251895

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In the one-dimensional zero-forcing case, the distinct constant functions
0 and 1 have zero bulk gradient terms against every test function, and
both have zero derivative everywhere. Constant traces likewise have zero
tangential derivative, so this is the basic obstruction to uniqueness
without an additional normalization. Boundary trace spaces are not
formalized here.
-/
namespace OMA.S_mo_251895

open MeasureTheory Set

theorem main : ∃ u₁ u₂ : ℝ → ℝ, u₁ ≠ u₂ ∧
    (∀ x, deriv u₁ x = 0 ∧ deriv u₂ x = 0) ∧
    (∀ v : ℝ → ℝ,
      (∫ x in Ioo (0 : ℝ) 1, deriv u₁ x * deriv v x) = 0 ∧
      (∫ x in Ioo (0 : ℝ) 1, deriv u₂ x * deriv v x) = 0) := by
  sorry
end OMA.S_mo_251895