import Mathlib

/-!
# No affine separator for a nearby square and L-shape

In the question, when 0 < ε ≤ 1/3, an affine polynomial cannot satisfy
the stated requirements. It already fails at the three L-shape points
(0,0), (ε,1), (1,ε) and the square point (2ε,2ε). Thus the degree must
be at least two in this range.

Source: https://mathoverflow.net/questions/307567
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_307567

theorem main : ∀ ε a b c : ℝ, 0 < ε → ε ≤ 1 / 3 →
    c ≤ 1 → a * ε + b + c ≤ 1 → a + b * ε + c ≤ 1 →
    2 ≤ a * (2 * ε) + b * (2 * ε) + c → False := by sorry

end OMA.S_mo_307567