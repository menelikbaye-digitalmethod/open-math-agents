import Mathlib

/-!
# A deterministic inclusion for an upper tail of an average

If an average of finitely many real values is at least t, then at least one
value is at least t. Applied pointwise with t = μ + x, this gives the event
inclusion underlying a union-bound estimate for the upper tail in the
question. The theorem states the deterministic inclusion only.

Source: https://mathoverflow.net/questions/149397
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_149397

theorem main : ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, ∀ t : ℝ,
    t ≤ (∑ i, X i) / n → ∃ i, t ≤ X i := by sorry

end OMA.S_mo_149397