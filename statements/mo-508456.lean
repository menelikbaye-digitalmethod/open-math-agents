import Mathlib

namespace OMA.S_mo_508456

open MeasureTheory

/-- The longest gap between the sorted fractional parts, including
both endpoint gaps, is the supremum of empty open intervals. -/
private noncomputable def dispersion (x : ℕ → ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    (∀ i : ℕ, i < n → Int.fract (α * (x i : ℝ)) ∉ Set.Ioo a b) ∧ d = b - a}

/-- MathOverflow 508456 (https://mathoverflow.net/questions/508456/).
For any increasing positive integer sequence, almost every real
multiplier has arbitrarily late normalized gaps of arbitrarily large size. -/
theorem main :
    ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
      ∀ᵐ α : ℝ ∂volume, ∀ R : ℝ, 0 < R → ∀ N : ℕ,
        ∃ n : ℕ, N ≤ n ∧ R < (n : ℝ) * dispersion x α n := by
  sorry

end OMA.S_mo_508456
