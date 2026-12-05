import OMAStatements.S_mo_460794
import Mathlib

-- Reduction mo-460794.R1 of Do uniquely Hamiltonian graphs have cycles of a sufficiently long length?
-- Credit: @t1c1

/-!
# The parity case of Thomason, and what is left

A cycle that uses `k` chords and misses `t` vertices has weight `n - t + k`, so the question asks for
a cycle with more chords than missed vertices. A second Hamiltonian cycle is such a cycle (`t = 0`).

Thomason's lollipop argument counts the Hamiltonian paths that start with a fixed edge at a vertex
`x`. The degree of `x` never enters the count, so it gives: if every vertex other than `x` has odd
degree, each edge at `x` lies in an even number of Hamiltonian cycles. Applied to a spanning
subgraph `G'` that contains the cycle `C`, this yields a second Hamiltonian cycle of `G'`, hence of
`G`, and that cycle contains a chord.

* `H1` is this case: some subgraph between `C` and `G` has odd degree at every vertex but one.
  It follows from Thomason's theorem (1978) and a count of the `n` edges of the new cycle.
* `H2` is the rest: every such subgraph has an even vertex besides the chosen one.

When every vertex has a chord, a subgraph as in `H1` exists exactly when at most one component of
the graph of chords has an odd number of vertices (choose degrees of the right parity inside each
component). So `H2` is the question for chord graphs with at least two odd components. This
settles, for instance, every graph of odd order whose chords form a connected graph.
-/

namespace OMA.R_mo_460794_R1

/-- The Thomason case: a spanning subgraph through `C` with at most one vertex of even degree. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∃ (G' : SimpleGraph V) (x : V), G' ≤ G ∧ (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      ∀ v, v ≠ x → Odd (G'.neighborSet v).ncard) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

/-- The remaining case: every subgraph through `C` has two vertices of even degree. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∀ v, ∃ w, G.Adj v w ∧ s(v, w) ∉ C.edges) →
    (∀ (G' : SimpleGraph V) (x : V), G' ≤ G → (∀ e ∈ C.edges, e ∈ G'.edgeSet) →
      ∃ v, v ≠ x ∧ ¬ Odd (G'.neighborSet v).ncard) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

theorem main : H1 → H2 → type_of% @OMA.S_mo_460794.main := by
  intro h1 h2 V _ _ G v₀ C hC hchord
  by_cases hQ : ∃ (G' : SimpleGraph V) (x : V), G' ≤ G ∧ (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      ∀ v, v ≠ x → Odd (G'.neighborSet v).ncard
  · exact h1 V G v₀ C hC hQ
  · refine h2 V G v₀ C hC hchord ?_
    intro G' x hle hsub
    by_contra hcon
    apply hQ
    refine ⟨G', x, hle, hsub, fun v hv => ?_⟩
    by_contra hodd
    exact hcon ⟨v, hv, hodd⟩

end OMA.R_mo_460794_R1
