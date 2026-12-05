import Mathlib

/-!
# Bipartite digraphs of any cardinality are kernel-perfect

Source: https://arxiv.org/abs/2611.29786, Lemma 2.6(1) (Section 2.1, canonical kernels of
bipartite digraphs) (Sjur Dyrkolbotn and Michal Walicki, "Parity-safe digraphs with countably
many ends are kernel-perfect")

A kernel of a digraph is an independent set `K` such that every vertex outside `K` has a
successor in `K`; a digraph is kernel-perfect if every induced subgraph has a kernel. Let
`B` be a bipartite digraph (every edge joins the colour classes `B₀` and `B₁`) on an
arbitrary, possibly infinite, vertex set, and let `Q` be a set of vertices. For
`T ⊆ Q ∩ B₀` let `Φ_Q(T)` be the set of `x ∈ Q ∩ B₀` all of whose successors in `Q` have a
successor in `T`, let `T(Q)` be the union of all `T ⊆ Q ∩ B₀` with `T ⊆ Φ_Q(T)`, and let
`κ(Q)` be `T(Q)` together with the vertices of `Q ∩ B₁` having no successor in `T(Q)`.
Lemma 2.6(1) says that `κ(Q)` is a kernel of the induced subgraph `B[Q]`, and hence that
every bipartite digraph is kernel-perfect.

Modelling notes. A digraph is a relation `E : V → V → Prop` on an arbitrary type, and
`E x y` means that `y` is a successor of `x`. A bipartition is a colouring `c : V → Bool`
that changes along every edge; `B₀` is the class `c = false`. Induced subgraphs are given
by vertex sets `Q : Set V`. This is the proved base lemma of the paper; the paper's main
theorem and the open conjecture on safe digraphs with uncountably many ends are not what is
stated here.
-/

namespace OMA.S_arxiv_2611_29786

/-- `K` is a kernel of the subgraph induced on `Q`: an independent subset of `Q` such that
every vertex of `Q` outside `K` has a successor in `K`. -/
def IsKernel {V : Type*} (E : V → V → Prop) (Q K : Set V) : Prop :=
  K ⊆ Q ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ E x y) ∧ ∀ x ∈ Q, x ∉ K → ∃ y ∈ K, E x y

/-- The operator `Φ_Q`: the vertices of `Q` of colour `0` all of whose successors in `Q`
have a successor in `T`. -/
def Phi {V : Type*} (E : V → V → Prop) (c : V → Bool) (Q T : Set V) : Set V :=
  {x | x ∈ Q ∧ c x = false ∧ ∀ y ∈ Q, E x y → ∃ z ∈ T, E y z}

/-- The set `T(Q)`: the union of all sets `T` of colour-`0` vertices of `Q` with
`T ⊆ Φ_Q(T)`. -/
def TSet {V : Type*} (E : V → V → Prop) (c : V → Bool) (Q : Set V) : Set V :=
  ⋃₀ {T | T ⊆ {x | x ∈ Q ∧ c x = false} ∧ T ⊆ Phi E c Q T}

/-- The canonical kernel `κ(Q)`: the set `T(Q)` together with the vertices of `Q` of colour
`1` that have no successor in `T(Q)`. -/
def kappa {V : Type*} (E : V → V → Prop) (c : V → Bool) (Q : Set V) : Set V :=
  TSet E c Q ∪ {y | y ∈ Q ∧ c y = true ∧ ∀ z ∈ TSet E c Q, ¬ E y z}

/-- Lemma 2.6(1): in a bipartite digraph, `κ(Q)` is a kernel of the subgraph induced on
`Q`, for every vertex set `Q`; so every bipartite digraph is kernel-perfect. -/
theorem main :
    ∀ (V : Type*) (E : V → V → Prop) (c : V → Bool), (∀ x y, E x y → c x ≠ c y) →
      (∀ Q : Set V, IsKernel E Q (kappa E c Q)) ∧ (∀ Q : Set V, ∃ K : Set V, IsKernel E Q K) := by
  sorry

end OMA.S_arxiv_2611_29786
