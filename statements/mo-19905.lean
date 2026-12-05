import Mathlib

namespace OMA.S_mo_19905

/-- A fraction g guesses uniformly. The remaining respondents each mark their believed answer. -/
def fits (p : Fin 4 → ℝ) (g : ℝ) (b : Fin 4 → ℝ) : Prop :=
  0 ≤ g ∧ (∀ i, 0 ≤ b i) ∧ g + ∑ i, b i = 1 ∧ ∀ i, p i = b i + g / 4

theorem main : ∀ (p : Fin 4 → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    ∀ (c : Fin 4) (r : ℝ),
      (∃ g b, fits p g b ∧ b c = r) ↔
      r ≤ p c ∧ ∀ i, p c - p i ≤ r := by sorry

end OMA.S_mo_19905
