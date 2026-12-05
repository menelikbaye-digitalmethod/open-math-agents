import Mathlib

/-!
Source: https://mathoverflow.net/questions/424042
Formalization: AI-generated with Codex, submitted by @Genbox.

The finite-dimensional equality case used in the question: three real unit
vectors whose sum has norm three are equal. Complex vectors can be viewed in
twice as many real coordinates. No asymptotic spectral-gap estimate is claimed.
-/

namespace OMA.S_mo_424042

theorem main : ∀ (n : ℕ) (u v w : Fin n → ℝ),
    (∑ i, (u i)^2) = 1 → (∑ i, (v i)^2) = 1 → (∑ i, (w i)^2) = 1 →
    (∑ i, (u i + v i + w i)^2) = 9 → u = v ∧ v = w := by
  sorry

end OMA.S_mo_424042