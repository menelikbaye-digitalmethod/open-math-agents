import Mathlib

/-!
# One binary-search query for the two-coordinate case
The question describes recovering coordinates using shifted argmax queries.
For x₂ = 1, comparing x₁ with the midpoint of an interval is a query with
shifts 0 and midpoint-1. Whichever coordinate wins, the corresponding new
interval still contains x₁ and has half the old length. Equality is assigned
to the first coordinate, as in the question.

Source: https://mathoverflow.net/questions/458321
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_458321

theorem main : ∀ x lo hi : ℝ, lo ≤ x → x ≤ hi →
    ((1 + ((lo+hi)/2-1) ≤ x) →
      (lo+hi)/2 ≤ x ∧ x ≤ hi ∧ hi-(lo+hi)/2 = (hi-lo)/2) ∧
    (¬ (1 + ((lo+hi)/2-1) ≤ x) →
      lo ≤ x ∧ x ≤ (lo+hi)/2 ∧ (lo+hi)/2-lo = (hi-lo)/2) := by sorry

end OMA.S_mo_458321