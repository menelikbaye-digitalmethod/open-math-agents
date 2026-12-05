import Mathlib

/-!
# When a sum of two projections is a projection

For two idempotent complex matrices P and Q, their sum is idempotent if
and only if PQ + QP = 0. In particular this applies when both cross-products
vanish, giving an algebraic sufficient condition relevant to the question.
The statement does not establish the contour-integral decomposition itself.

Source: https://mathoverflow.net/questions/220490
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_220490

theorem main : ∀ n : ℕ, ∀ P Q : Matrix (Fin n) (Fin n) ℂ,
    P * P = P → Q * Q = Q → ((P + Q) * (P + Q) = P + Q ↔ P * Q + Q * P = 0) := by sorry

end OMA.S_mo_220490