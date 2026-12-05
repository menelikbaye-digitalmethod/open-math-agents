import Mathlib

/-!
# Hadwiger's conjecture

Source: https://arxiv.org/abs/1809.05975
(Graphs with no K_9^= minor are 10-colorable)
Credit: @faddat

From the abstract: Hadwiger's conjecture claims that any graph with no K_t minor is
(t - 1)-colorable. This has been proved for t <= 6, but remains open for t >= 7.

A finite graph G has a K_t minor if and only if there are t pairwise disjoint nonempty
sets of vertices, each inducing a connected subgraph of G, such that any two of them are
joined by at least one edge of G (contracting each set to a vertex gives K_t).
-/

namespace OMA.S_arxiv_1809_05975

/-- `G` has a `K_t` minor: `t` pairwise disjoint nonempty connected vertex sets, any two
joined by an edge. -/
def HasCompleteMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V,
    (∀ i, (B i).Nonempty ∧ (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- Hadwiger's conjecture: a finite graph with no `K_t` minor is `(t - 1)`-colorable. -/
theorem main : ∀ (t : ℕ), 0 < t → ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    ¬ HasCompleteMinor G t → G.Colorable (t - 1) := by
  sorry

end OMA.S_arxiv_1809_05975
