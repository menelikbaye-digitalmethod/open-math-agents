import Mathlib

/-!
# Localizing Bondy's metaconjecture on hamiltonicity

Source: https://mathoverflow.net/questions/251557 (D. Ror., 6 October 2016).
Credit: @marcusbuffett

A graph `G` on `n` vertices is Hamiltonian when it has a cycle of length `n`, and pancyclic when
it has a cycle of length `l` for every `3 ≤ l ≤ n`. For a graph property `P`, a graph is locally
`P` when the neighbourhood of every vertex (the subgraph induced on its neighbours) has `P`.
The question asks whether the following can be proved:

  Tentative Subconjecture. Let `P` be a graph property such that every connected graph on at
  least `3` vertices that is locally `P` is Hamiltonian. Then every connected graph on at least
  `3` vertices that is locally `P` is pancyclic.

That implication is the statement `main` below. The question also mentions that a monotonicity
assumption on `P` might be useful; that optional variant is not stated here.

Conventions used in this translation:
* graphs are finite simple graphs (`SimpleGraph V` on a `Fintype V`), and the number of vertices
  is `Fintype.card V`;
* a graph property is a predicate on simple graphs on arbitrary vertex types that takes the same
  value on isomorphic graphs (`IsGraphProperty`);
* the neighbourhood of `v` is `G.induce (G.neighborSet v)`;
* Hamiltonian is Mathlib's `SimpleGraph.IsHamiltonian`, and a cycle of length `l` is a closed walk
  `c` with `c.IsCycle` and `c.length = l`.
-/

namespace OMA.S_mo_251557

/-- A graph property: a predicate on simple graphs that is invariant under graph isomorphism. -/
def IsGraphProperty (P : (W : Type) → SimpleGraph W → Prop) : Prop :=
  ∀ (W W' : Type) (H : SimpleGraph W) (H' : SimpleGraph W'),
    Nonempty (H ≃g H') → (P W H ↔ P W' H')

/-- `G` is locally `P`: the neighbourhood of every vertex has property `P`. -/
def IsLocally (P : (W : Type) → SimpleGraph W → Prop) {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, P (G.neighborSet v) (G.induce (G.neighborSet v))

/-- `G` is pancyclic: it has a cycle of every length `l` with `3 ≤ l ≤ n`. -/
def IsPancyclic {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ l : ℕ, 3 ≤ l → l ≤ Fintype.card V → ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l

/-- The Tentative Subconjecture of the question. -/
theorem main :
    ∀ P : (W : Type) → SimpleGraph W → Prop, IsGraphProperty P →
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.Connected → 3 ≤ Fintype.card V → IsLocally P G → G.IsHamiltonian) →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.Connected → 3 ≤ Fintype.card V → IsLocally P G → IsPancyclic G := by
  sorry

end OMA.S_mo_251557
