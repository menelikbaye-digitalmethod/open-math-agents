import Mathlib

/-!
# Exact perturbation identity for the Gram projection

If B is a left inverse to the perturbed Gram matrix, the projection onto the
columns of X+W sends X to X+W minus the projection of W. This deterministic
identity addresses the displayed matrix expression in the question, without
asserting any probabilistic concentration bound.

Source: https://mathoverflow.net/questions/371274
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_371274

open Matrix

theorem main : ∀ (m n : ℕ) (X W : Matrix (Fin m) (Fin n) ℝ)
  (B : Matrix (Fin n) (Fin n) ℝ),
  B * ((X+W).transpose * (X+W)) = 1 →
  ((X+W) * B * (X+W).transpose) * X =
    X + W - ((X+W) * B * (X+W).transpose) * W := by sorry

end OMA.S_mo_371274