import Mathlib

/-! Source: https://mathoverflow.net/questions/177853 -/

namespace OMA.S_mo_177853

open Set

/-- Reflexivity is sufficient for a nested sequence of closed convex subsets
with uniformly bounded distance from the origin to have nonempty intersection.
The bound below is allowed to be larger than the supremum of the distances. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E], Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
    ∀ (C : ℕ → Set E), Antitone C →
      (∀ n, IsClosed (C n)) → (∀ n, Convex ℝ (C n)) →
      (∃ R : ℝ, ∀ n, ∃ x ∈ C n, ‖x‖ ≤ R) →
      (⋂ n, C n).Nonempty := by sorry

end OMA.S_mo_177853
