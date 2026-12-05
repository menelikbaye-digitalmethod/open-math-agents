import Mathlib

namespace OMA.S_arxiv_2411_16548

/-- Every vertex on a side of a shortest-path triangle is within s of
one of the other two shortest paths. -/
def SlimTriangles {V : Type} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ (u v x : V) (p : G.Walk u v) (q : G.Walk v x) (r : G.Walk u x),
    p.length = G.dist u v → q.length = G.dist v x → r.length = G.dist u x →
      ∀ w ∈ q.support, (∃ y ∈ p.support, G.dist w y ≤ s) ∨
        (∃ y ∈ r.support, G.dist w y ≤ s)

def BowMetric {V : Type} (G : SimpleGraph V) (l m : ℕ) : Prop :=
  ∀ u v w x : V, G.dist u w = G.dist u v + G.dist v w →
    G.dist v x = G.dist v w + G.dist w x → l < G.dist v w →
    G.dist u v + G.dist v w + G.dist w x ≤ G.dist u x + m

/--
Feodor F. Dragan, Guillaume Ducoffe, Michel Habib, and Laurent Viennot,
*Bow Metrics and Hyperbolicity*, arXiv:2411.16548v1, Proposition 3
(https://arxiv.org/abs/2411.16548).

For connected graphs, s-slim shortest-path triangles imply the
(s, 2s)-bow metric bound.
-/
theorem main : ∀ (V : Type) (G : SimpleGraph V) (s : ℕ), G.Connected →
    SlimTriangles G s → BowMetric G s (2 * s) := by sorry

end OMA.S_arxiv_2411_16548
