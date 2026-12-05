import Mathlib

/-!
# The parallel-plank inequality for a disk

Source: https://mathoverflow.net/questions/218884
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We formalize the common-direction case of the disk covering inequality
in the question. The i-th plank consists of points with first coordinate
between aᵢ and bᵢ. If these planks cover the disk, the sum of widths is at
least its diameter.
-/

namespace OMA.S_mo_218884

theorem main : ∀ (n : ℕ) (r : ℝ) (a b : Fin n → ℝ),
    0 ≤ r → (∀ i, a i ≤ b i) →
    (∀ x y : ℝ, x^2+y^2 ≤ r^2 → ∃ i, a i ≤ x ∧ x ≤ b i) →
    2*r ≤ ∑ i, (b i - a i) := by
  sorry

end OMA.S_mo_218884