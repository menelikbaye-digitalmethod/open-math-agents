import Mathlib

/-!
# The v-number of a connected graph is bounded by its edge domination number and by ⌊(n-1)/2⌋

Source: https://arxiv.org/abs/2603.04876, Proposition 3.2 and Lemma 3.4 (Prativa Biswas,
Mousumi Mandal and Kamalesh Saha, "Lattice points arising from regularity and v-number of
Graphs: Whisker and Cameron-Walker")

For a finite simple graph `G`, the paper works with the combinatorial description of the
v-number of the edge ideal of `G` (its Definition 2.4): `v(G)` is the least size of an
independent set `A` of vertices whose open neighbourhood `N(A)` is a vertex cover of `G`.
The edge domination number `γ_e(G)` (Definition 3.1) is the least size of a maximal matching.

* Proposition 3.2: if `G` is connected with `n ≥ 3` vertices, then
  `v(G) ≤ min {γ_e(G), ⌊(n - 1) / 2⌋}`.
* Lemma 3.4: if `x, y, z` are vertices with `xy` and `yz` edges, `deg y = 2` and `deg z = 1`,
  then every independent set `A` such that `N(A)` is a vertex cover meets `{x, y, z}`.

Modelling notes. A matching is a finite set of edges (elements of `Sym2 V` lying in
`G.edgeSet`) no two of which share a vertex, and it is maximal when it is maximal for
inclusion among matchings. Both invariants are infima of sets of natural numbers; these sets
are nonempty for the graphs of Proposition 3.2. The degree conditions of Lemma 3.4 are
written as `N(y) ⊆ {x, z}` and `N(z) ⊆ {y}`, which together with the two edges say exactly
`deg y = 2` and `deg z = 1`. These are two proved auxiliary results of the paper; the paper's
conjecture on the pairs (regularity, v-number) of chordal graphs is not what is stated here.
-/

namespace OMA.S_arxiv_2603_04876

/-- `A` is an independent set of `G` whose open neighbourhood
`N(A) = {u | u is adjacent to some a ∈ A}` is a vertex cover of `G`
(every edge has an endpoint in `N(A)`). -/
def IsVSet {V : Type*} (G : SimpleGraph V) (A : Finset V) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧
    ∀ u w, G.Adj u w → (∃ a ∈ A, G.Adj a u) ∨ (∃ a ∈ A, G.Adj a w)

/-- The v-number of `G` (Definition 2.4 of the paper): the least size of an independent set
whose open neighbourhood is a vertex cover. -/
noncomputable def vNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A : Finset V, IsVSet G A ∧ A.card = k}

/-- `M` is a matching of `G`: a set of edges of `G` no two of which share a vertex. -/
def IsMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ u, u ∈ e → u ∈ f → e = f

/-- The edge domination number `γ_e(G)` (Definition 3.1 of the paper): the least size of a
maximal matching of `G`. -/
noncomputable def edgeDominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ M : Finset (Sym2 V), Maximal (IsMatching G) M ∧ M.card = k}

/-- Proposition 3.2 and Lemma 3.4 of the paper. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (G.Connected → 3 ≤ Fintype.card V →
        vNumber G ≤ min (edgeDominationNumber G) ((Fintype.card V - 1) / 2)) ∧
      (∀ x y z : V, G.Adj x y → G.Adj y z → (∀ w, G.Adj y w → w = x ∨ w = z) →
        (∀ w, G.Adj z w → w = y) →
        ∀ A : Finset V, IsVSet G A → x ∈ A ∨ y ∈ A ∨ z ∈ A) := by
  sorry

end OMA.S_arxiv_2603_04876
