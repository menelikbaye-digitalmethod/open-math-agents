import Mathlib

/-!
# Equal-coordinate maximum for a complete homogeneous polynomial

For the pair n = 2, m = 2 in the question, the sum is x² + xy + y².
On the real unit circle it attains its maximum at equal coordinates.

Source: https://mathoverflow.net/questions/139299
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
-/

namespace OMA.S_mo_139299

theorem main : ∃ t : ℝ, t ^ 2 + t ^ 2 = 1 ∧
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      x ^ 2 + x * y + y ^ 2 ≤ t ^ 2 + t * t + t ^ 2 := by sorry

end OMA.S_mo_139299