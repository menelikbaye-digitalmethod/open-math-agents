import Mathlib

/-!
# A diameter bound for a large Hamming-cube subset

A binary n-vector is represented by its set of 1-coordinates. If a subset
of the cube has more than half of its 2ⁿ vertices, it contains a vector and
its bitwise complement. Their Hamming distance is n, so the diameter is n.
This gives an exact bound in the more-than-half case of the question.

Source: https://mathoverflow.net/questions/286594
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_286594

theorem main : ∀ n : ℕ, ∀ s : Finset (Finset (Fin n)), 2 ^ n < 2 * s.card →
    ∃ a ∈ s, ∃ b ∈ s, ∀ i, (i ∈ a ↔ i ∉ b) := by sorry

end OMA.S_mo_286594