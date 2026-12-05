import Mathlib

/-!
# Finding integer points inside of a parallelogram

Source: https://mathoverflow.net/questions/139639
Credit: @marcusbuffett
-/

namespace OMA.S_mo_139639

open scoped BigOperators

/-- The parallelogram contains an interior lattice point exactly when a
bounded search over integer abscissas finds an ordinate. For each abscissa
only the least integer above both lower lines needs to be checked. -/
theorem main : ∀ (a c b₁ b₂ b₃ b₄ : ℝ), a ≠ c →
    let l := (b₄ - b₁) / (a - c)
    let u := (b₃ - b₂) / (a - c)
    (∃ x y : ℤ, (y : ℝ) < a * x + b₁ ∧ a * x + b₂ < y ∧
      (y : ℝ) < c * x + b₃ ∧ c * x + b₄ < y) ↔
      ∃ x ∈ Finset.Icc (⌊min l u⌋ + 1) (⌈max l u⌉ - 1),
        ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) <
          min (a * x + b₁) (c * x + b₃) := by
  sorry

end OMA.S_mo_139639
