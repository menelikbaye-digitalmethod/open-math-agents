import Mathlib

/-!
# A linear program with no vertices
The question suggests that a linear-programming optimum can be found by
searching its vertices. The feasible strip {(x,y): 0 ≤ y ≤ 1} has maximum
objective y equal to 1, but every feasible point is the midpoint of two
distinct feasible points, so the strip has no vertices.

Source: https://mathoverflow.net/questions/245013
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_245013

def feasible (p : ℝ × ℝ) : Prop := 0 ≤ p.2 ∧ p.2 ≤ 1

theorem main : (∀ p : ℝ × ℝ, feasible p → p.2 ≤ 1) ∧
    (∃ p : ℝ × ℝ, feasible p ∧ p.2 = 1) ∧
    (∀ p : ℝ × ℝ, feasible p → ∃ q r : ℝ × ℝ,
      feasible q ∧ feasible r ∧ q ≠ r ∧
      p.1 = (q.1+r.1)/2 ∧ p.2 = (q.2+r.2)/2) := by sorry

end OMA.S_mo_245013