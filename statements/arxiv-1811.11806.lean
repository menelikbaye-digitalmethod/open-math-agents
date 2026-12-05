import Mathlib

namespace OMA.S_arxiv_1811_11806

/-- Theorem 2.1 of Tom Kelly and Luke Postle, *Fractional coloring with local
demands and applications to degree-sequence bounds on the independence number*
(https://arxiv.org/abs/1811.11806). A vertex of degree (d) may demand up to
(1/(d+1)) of the palette. The conclusion uses the equivalent discrete
form of a fractional coloring in Definitions 1.2 and 1.3 and Proposition 1.4. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ),
      (∀ v, 0 ≤ f v) → (∀ v, f v ≤ 1 / ((G.degree v : ℚ) + 1)) →
      ∃ N : ℕ, 0 < N ∧ (∀ v, ∃ k : ℤ, (k : ℚ) = N * f v) ∧
        ∃ colors : V → Finset (Fin N),
          (∀ v, (N : ℚ) * f v ≤ (colors v).card) ∧
          (∀ u v, G.Adj u v → Disjoint (colors u) (colors v)) := by
  sorry

end OMA.S_arxiv_1811_11806
