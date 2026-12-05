import Mathlib

/-!
# A uniform ℓ¹ sufficient condition for bounded Rademacher series

If the columns of the coefficient array have uniformly bounded ℓ¹ sums,
then every signed series is bounded by the same constant, for every sign
sequence. This gives a deterministic sufficient condition in the question;
it is not claimed to be necessary.

Source: https://mathoverflow.net/questions/396068
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_396068

theorem main : ∀ (a : ℕ → ℕ → ℝ) (X : ℕ → ℝ) (C : ℝ),
  (∀ i, |X i| ≤ 1) → (∀ j, Summable fun i => |a i j|) →
  (∀ j, (∑' i, |a i j|) ≤ C) →
  ∀ j, |∑' i, a i j * X i| ≤ C := by sorry

end OMA.S_mo_396068