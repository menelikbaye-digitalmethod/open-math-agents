import Mathlib

/-!
# Turán's theorem

Source: https://mathoverflow.net/questions/449579

Turán's theorem, as quoted in the question: a graph on N vertices containing no complete subgraph
K_{p+1} has at most (1 - 1/p) N^2 / 2 edges. (The question asks about a weight-transfer proof; the
statement formalized here is the theorem itself.)
-/

namespace OMA.S_mo_449579

theorem main : ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (p : ℕ), 0 < p →
    G.CliqueFree (p + 1) →
    (G.edgeSet.ncard : ℝ) ≤ (1 - 1 / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  sorry
end OMA.S_mo_449579
