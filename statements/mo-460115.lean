import Mathlib

/-! Local real branches of a quadratic implicit equation at a double root.
Nonnegativity of the completed-square remainder characterizes local
solvability, and continuity of the coefficients gives continuous branches.

Source: https://mathoverflow.net/questions/460115
-/

namespace OMA.S_mo_460115

open Filter Topology

theorem main :
    (∀ (b c : ℝ → ℝ) (x₀ : ℝ), ContinuousAt b x₀ → ContinuousAt c x₀ → c x₀ = 0 →
      ((∀ᶠ x in 𝓝 x₀, 0 ≤ c x) ↔
        (∃ y : ℝ → ℝ, ContinuousAt y x₀ ∧ y x₀ = b x₀ ∧
          ∀ᶠ x in 𝓝 x₀, (y x - b x) ^ 2 - c x = 0))) ∧
    (∃ yPlus yMinus : ℝ → ℝ, ContDiff ℝ ⊤ yPlus ∧ ContDiff ℝ ⊤ yMinus ∧
      yPlus 0 = 0 ∧ yMinus 0 = 0 ∧
      (∀ x, yPlus x ^ 2 - Real.sin x ^ 2 = 0 ∧ yMinus x ^ 2 - Real.sin x ^ 2 = 0) ∧
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), yPlus x ≠ yMinus x)) := by sorry

end OMA.S_mo_460115
