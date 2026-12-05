import Mathlib

/-!
# Sums of ring norms

The question observes that finite sums of ring norms are ring norms. We
prove the two-summand case on an arbitrary ring, using exactly the
nonnegativity, definiteness, triangle and submultiplicativity axioms
stated in the question.

Source: https://mathoverflow.net/questions/446144
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_446144

def IsRingNorm {R : Type*} [Ring R] (N : R → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ x y, N (x + y) ≤ N x + N y) ∧ (∀ x y, N (x * y) ≤ N x * N y)

theorem main : ∀ (R : Type*) [Ring R] (f g : R → ℝ), IsRingNorm f → IsRingNorm g →
    IsRingNorm (fun x => f x + g x) := by sorry

end OMA.S_mo_446144