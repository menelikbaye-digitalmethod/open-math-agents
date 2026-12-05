import Mathlib

/-!
# Nonuniqueness for the L¹ location problem

In the question's p = 1 case, take the two data points 0 and 1. Every point
of [0,1] minimizes |x| + |x-1|, and no other point does. In particular,
the proposed uniqueness claim fails at p = 1.

Source: https://mathoverflow.net/questions/429496
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_429496

theorem main : ∀ x : ℝ,
    (∀ z : ℝ, |x| + |x - 1| ≤ |z| + |z - 1|) ↔ 0 ≤ x ∧ x ≤ 1 := by sorry

end OMA.S_mo_429496