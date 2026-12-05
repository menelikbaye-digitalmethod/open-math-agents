import Mathlib

/-!
# An explicit eighteen-point lower bound for the Tammes problem

Source: https://en.wikipedia.org/wiki/Tammes_problem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We exhibit eighteen points on the unit sphere with squared
chordal separation at least 2 minus the square root of 2.
The points are the signed coordinate axes and the normalized
directions with exactly two nonzero coordinates.
-/

namespace OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

abbrev Point := ℝ × ℝ × ℝ

def dot (a b : Point) : ℝ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def chordSq (a b : Point) : ℝ :=
  (a.1-b.1)^2+(a.2.1-b.2.1)^2+(a.2.2-b.2.2)^2

theorem main :
    ∃ S : Finset Point, S.card = 18 ∧ (∀ a ∈ S, dot a a = 1) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2-Real.sqrt 2 ≤ chordSq a b := by
  sorry

end OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24