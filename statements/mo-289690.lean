import Mathlib

/-!
# The normalized solutions need not be orthogonal

Source: https://mathoverflow.net/questions/289690
Credit: @marcusbuffett

The question does not specify an interval or weight. Use the ordinary
Lebesgue inner product on [-1,1]. The statement gives a smooth positive
coefficient p and two members of the proposed family, the normalized
solutions ψ₀ and ψ₁, whose inner product is nonzero.
-/

namespace OMA.S_mo_289690

open MeasureTheory

def NormalizedSolution (p : ℝ → ℝ) (n : ℕ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ y 0 = 1 ∧ deriv y 0 = 0 ∧
    ∀ x, p x * deriv (deriv y) x - 2 * (n : ℝ) * deriv p x * deriv y x +
      2 * (n : ℝ) * (2 * (n : ℝ) + 1) * y x = 0

theorem main : ∃ p f g : ℝ → ℝ,
    ContDiff ℝ 2 p ∧ (∀ x, 0 < p x) ∧ NormalizedSolution p 0 f ∧
      NormalizedSolution p 1 g ∧ f ≠ g ∧
      (∫ x in (-1 : ℝ)..1, f x * g x) ≠ 0 := by
  sorry

end OMA.S_mo_289690
