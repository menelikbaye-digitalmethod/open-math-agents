import Mathlib

open scoped ContDiff

namespace OMA.S_arxiv_2605_04810

def interval : Set ℝ := Set.Icc 0 1

def square : Set (ℝ × ℝ) := interval ×ˢ interval

/-- The equation on the square, using the one-sided time derivative at endpoints. -/
def SatisfiesEquation (M f : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ interval, ∀ x ∈ interval, 0 < x →
    HasDerivWithinAt (fun s => f (s, x))
      ((M (t, x) * f (t, x) - M (t, 0) * f (t, 0)) / x) interval t

/-- Theorem 1.1, part 1, of https://arxiv.org/html/2605.04810. -/
theorem main :
    ∃ M f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ M square ∧ ContDiffOn ℝ ∞ f square ∧
      (∀ p ∈ square, 0 < M p) ∧ SatisfiesEquation M f ∧
      (∃ t ∈ interval, f (t, 0) ≠ 0) ∧
      (∀ x ∈ interval, f (0, x) = 0 ∧ f (1, x) = 0) := by
  sorry

end OMA.S_arxiv_2605_04810
