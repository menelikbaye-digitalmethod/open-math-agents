import Mathlib

/-!
# Loss dissipation in scalar quadratic gradient flow

For a one-sample scalar model f(w) = w², the mean squared error is
(w²-y)² and gradient flow satisfies w' = -4w(w²-y). In this special case
of the question, the loss derivative is -16w²(w²-y)² and is nonpositive.

Source: https://mathoverflow.net/questions/402181
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_402181

theorem main : ∀ y t : ℝ, ∀ w : ℝ → ℝ,
    HasDerivAt w (-4 * w t * ((w t) ^ 2 - y)) t →
    HasDerivAt (fun s => ((w s) ^ 2 - y) ^ 2)
      (-16 * (w t) ^ 2 * ((w t) ^ 2 - y) ^ 2) t ∧
    -16 * (w t) ^ 2 * ((w t) ^ 2 - y) ^ 2 ≤ 0 := by sorry

end OMA.S_mo_402181