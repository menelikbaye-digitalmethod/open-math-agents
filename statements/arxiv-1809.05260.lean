import Mathlib

/-!
# Sharp conditions for the existence of an even $[a,b]$-factor in a graph

Source: https://arxiv.org/abs/1809.05260
(Eun-Kyung Cho, Jong Yoon Hyun, Suil O, Jeong Rye Park).

Credit: @marcusbuffett

An even `[a,b]`-factor of a graph `G` is a spanning subgraph `F` of `G` in which every vertex has
even degree `d_F(v)` with `a ≤ d_F(v) ≤ b`.

The paper quotes Matsuda's conjecture (Conjecture 1.1): let `2 ≤ a ≤ b` be even integers; if `G`
is an `n`-vertex graph with (i) edge-connectivity at least `2`, (ii) `n ≥ 2a + b + (a² - 3a)/b - 2`,
(iii) minimum degree `δ(G) ≥ a`, and (iv) `σ₂(G) ≥ 2an/(a+b)`, where
`σ₂(G) = min_{uv ∉ E(G)} (d(u) + d(v))`, then `G` contains an even `[a,b]`-factor.

The abstract states: in this paper, we provide counterexamples (Example 2.1, Proposition 2.2,
and Example 2.3, Proposition 2.4). This file states that result: Matsuda's conjecture is false.

Conventions: graphs are simple graphs on `Fin n`; edge-connectivity at least `2` is Mathlib's
`SimpleGraph.IsEdgeConnected G 2`; condition (iv) quantifies over all pairs of distinct
non-adjacent vertices (it is vacuous for a complete graph); the bounds in (ii) and (iv) are
compared in `ℚ`.
-/

namespace OMA.S_arxiv_1809_05260

open SimpleGraph Classical

/-- `F` is an even `[a,b]`-factor of `G`: a spanning subgraph of `G` in which every vertex has
even degree between `a` and `b`. -/
def IsEvenFactor {n : ℕ} (G F : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  F ≤ G ∧ ∀ v, Even (F.degree v) ∧ a ≤ F.degree v ∧ F.degree v ≤ b

/-- Matsuda's conjecture, Conjecture 1.1 of the source. -/
def MatsudaConjecture : Prop :=
  ∀ a b : ℕ, Even a → Even b → 2 ≤ a → a ≤ b →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsEdgeConnected 2 →
      (2 * a + b + ((a : ℚ) ^ 2 - 3 * a) / b - 2 ≤ n) →
      (∀ v, a ≤ G.degree v) →
      (∀ u v, u ≠ v → ¬ G.Adj u v → (2 * a * n : ℚ) / (a + b) ≤ G.degree u + G.degree v) →
      ∃ F : SimpleGraph (Fin n), IsEvenFactor G F a b

/-- The source provides counterexamples to Matsuda's conjecture. -/
theorem main : ¬ MatsudaConjecture := by
  sorry

end OMA.S_arxiv_1809_05260
