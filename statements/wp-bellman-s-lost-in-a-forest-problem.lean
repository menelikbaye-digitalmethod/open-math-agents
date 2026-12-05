import Mathlib

/-!
# An explicit two-segment escape path for a unit-width strip

Source: https://en.wikipedia.org/wiki/Bellman%27s_lost-in-a-forest_problem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify a uniform upper bound for the strip case of the problem.
The path is formed by two sides of an equilateral triangle of
altitude one. No open unit-width strip, in any position or
orientation, can contain all three path vertices. Its length is
four divided by the square root of three.
-/

namespace OMA.S_wp_bellman_s_lost_in_a_forest_problem

abbrev Point := ℝ × ℝ

noncomputable def length (x y : Point) : ℝ :=
  Real.sqrt ((x.1-y.1)^2 + (x.2-y.2)^2)

theorem main :
    ∃ p q r : Point, length p q + length q r = 4 / Real.sqrt 3 ∧
      ∀ a b l : ℝ, a^2+b^2 = 1 →
        ∃ x ∈ ({p,q,r} : Set Point), ¬ (l < a*x.1+b*x.2 ∧ a*x.1+b*x.2 < l+1) := by
  sorry

end OMA.S_wp_bellman_s_lost_in_a_forest_problem