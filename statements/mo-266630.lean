import Mathlib

/-!
# Gap bounds for integer points near a quadratic asymptote

Source: MathOverflow question 266630 (https://mathoverflow.net/questions/266630).
For two distinct solutions, the sum of their coordinate differences weighted
by 1 and √d exceeds T/(2√B). This gives a bound in the maximum-coordinate
distance. In the shrinking linear form x − y√d itself, no positive uniform
separation follows, even for fixed d, B, T satisfying the specified conditions.
-/

namespace OMA.S_mo_266630

noncomputable def minusForm (d : ℕ) (p : ℤ × ℤ) : ℝ := p.1 - Real.sqrt d * p.2
noncomputable def plusForm (d : ℕ) (p : ℤ × ℤ) : ℝ := p.1 + Real.sqrt d * p.2

def admissible (d : ℕ) (B T : ℝ) (p : ℤ × ℤ) : Prop :=
  |(p.1 : ℝ)^2 - d * (p.2 : ℝ)^2| ≤ B ∧
    |minusForm d p| < Real.sqrt B / T ∧ Real.sqrt B * T < |plusForm d p|

theorem main :
    (∀ (d : ℕ) (B T : ℝ) (p q : ℤ × ℤ),
      ¬ IsSquare d → 1 < B → 1 < T → admissible d B T p → admissible d B T q → p ≠ q →
      T / (2 * Real.sqrt B * (1 + Real.sqrt d)) <
        max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ p q : ℤ × ℤ, p ≠ q ∧
      admissible 2 4 3 p ∧ admissible 2 4 3 q ∧ |minusForm 2 p - minusForm 2 q| < ε) := by
  sorry

end OMA.S_mo_266630
