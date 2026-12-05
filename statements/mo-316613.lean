import Mathlib

/-!
# Counting the three-cluster acute-triangle construction

Source: https://mathoverflow.net/questions/316613

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For three clusters of m points, the source lists m³ + 3m·choose(m,2)
acute triangles. The algebra below shows this count is at least 5/9 of
choose(3m,3), for m ≥ 1. It does not formalize the geometric construction
or the upper bound in the question.
-/
namespace OMA.S_mo_316613

theorem main : ∀ (m : ℝ) (hm : 1 ≤ m),
    let good := m^3 + 3*m*(m*(m-1)/2)
    let total := (3*m)*(3*m-1)*(3*m-2)/6
    9*good - 5*total = 9*m^2 - 5*m ∧ 5*total ≤ 9*good := by
  sorry
end OMA.S_mo_316613
