import Mathlib

/-!
# A124003: Vertex Reconstruction Conjecture (Universal Reconstruction Number)

Source: https://oeis.org/A124003
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture (Kelly–Ulam Vertex Reconstruction Conjecture): Every finite simple graph on
`n ≥ 3` vertices is uniquely determined up to isomorphism by its deck (the multiset of
isomorphism classes of its vertex-deleted induced subgraphs).
-/

namespace OMA.S_oeis_a124003

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (G₁ G₂ : SimpleGraph (Fin n)),
        (∃ σ : Fin n ≃ Fin n, ∀ v : Fin n,
          Nonempty (G₁.induce {x : Fin n | x ≠ v} ≃g G₂.induce {x : Fin n | x ≠ σ v})) →
        Nonempty (G₁ ≃g G₂) := by
  sorry

end OMA.S_oeis_a124003
