import Mathlib

/-!
# Nonattainment in a two-term exponential optimization

For n = 2, d = 1, and x₁ = x₂ = 1 in the question, if 0 < c₁ < c₂,
increasing w₂ by 1 strictly increases the objective for every choice of
nonnegative w₁,w₂. Consequently this instance has no maximizer.

Source: https://mathoverflow.net/questions/356183
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_356183

noncomputable def objective (c₁ c₂ u v : ℝ) : ℝ :=
  (c₁ * Real.exp u + c₂ * Real.exp v) / (Real.exp u + Real.exp v)

theorem main : ∀ c₁ c₂ u v : ℝ, 0 < c₁ → c₁ < c₂ → 0 ≤ u → 0 ≤ v →
    objective c₁ c₂ u v < objective c₁ c₂ u (v + 1) := by sorry

end OMA.S_mo_356183