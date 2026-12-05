import Mathlib

/-!
# Cyclic groups minimise the number of edges of the cyclic subgroup graph

Source: https://arxiv.org/abs/2302.05784
(Marius Tarnauceanu, On the number of edges of cyclic subgroup graphs of finite groups)
Credit: @faddat

Definition from the paper (Introduction). The cyclic subgroup graph C(G)* of a group G
has as vertex set the poset C(G) of cyclic subgroups of G, and two vertices H1 and H2
are connected by an edge if and only if H1 <= H2 and H1 < K < H2 for no cyclic subgroup
K of G. It is the Hasse diagram of the poset of cyclic subgroups of G, viewed as a
simple undirected graph. In particular an edge joins two distinct subgroups, so H1 < H2.

Theorem 1.1 of the paper: if G is a finite group of order n which is nilpotent or of odd
order, then |E(C(G)*)| >= |E(C(Z_n)*)|.

Conjecture (stated after Theorem 1.1): the inequality |E(C(G)*)| >= |E(C(Z_n)*)| also
holds for any group G of even order n.

The paper notes that equality can hold for non-cyclic groups of even order, for example
|E(C(A_4)*)| = |E(C(Dic_3)*)| = |E(C(Z_12)*)| = 7, so only the inequality is conjectured.
-/

namespace OMA.S_arxiv_2302_05784

/-- The number of edges of the cyclic subgroup graph of `G`: the number of pairs
`H₁ < H₂` of cyclic subgroups of `G` with no cyclic subgroup strictly between them. -/
noncomputable def edgeCount (G : Type) [Group G] : ℕ :=
  Set.ncard {p : Subgroup G × Subgroup G |
    IsCyclic p.1 ∧ IsCyclic p.2 ∧ p.1 < p.2 ∧
      ¬ ∃ K : Subgroup G, IsCyclic K ∧ p.1 < K ∧ K < p.2}

/-- Conjecture: a finite group of even order `n` has at least as many edges in its
cyclic subgroup graph as the cyclic group of order `n`. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) →
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G := by
  sorry

end OMA.S_arxiv_2302_05784
