import Mathlib

namespace OMA.S_arxiv_2204_07928

/-!
# The List Colouring Reconfiguration Conjecture

arXiv:2204.07928 (S. Cambie, W. Cames van Batenburg, D. W. Cranston), Optimally reconfiguring
list and correspondence colourings, conjecture from the abstract:

If L is a list-assignment for a graph G with |L(v)| >= d(v) + 2 for all v in V(G), then
diam C_L(G) <= n(G) + mu(G).

Here an L-colouring is a proper colouring c of G with c(v) in L(v) for every vertex v, the
reconfiguration graph C_L(G) has the L-colourings as vertices, two of them adjacent when they
differ on exactly one vertex of G, n(G) is the number of vertices and mu(G) is the matching
number of G.

Conventions. The graph is a simple graph on a finite type `V`, colours are natural numbers and a
list-assignment is `L : V → Finset ℕ`. The diameter is the extended diameter `ediam` of the
reconfiguration graph (the supremum of the extended distances `edist`, with value ⊤ when the
graph is disconnected). The matching number is the largest `k` for which there are `k` edges
with pairwise disjoint endpoint sets. Only the list version is stated; the companion
correspondence-colouring conjecture of the same abstract is not formalized here.

The conjecture is false: W. Cames van Batenburg, Large diameter for (Δ+2)-colouring
reconfiguration, arXiv:2611.17022, Theorem 3, gives for t = 5 a graph with 25 vertices, maximum
degree 8 and matching number 5 whose reconfiguration graph of proper 10-colourings (the list
assignment with every list equal to ten colours) has diameter at least 31 > 25 + 5. We state the
negation of the conjecture.
-/

open Classical

/-- `c` is an `L`-colouring of `G`: a proper colouring with `c v ∈ L v` for every vertex. -/
def IsLColouring {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The reconfiguration graph `C_L(G)`: two `L`-colourings are adjacent when they differ on
exactly one vertex of `G`. -/
def recolGraph {V : Type} (G : SimpleGraph V) (L : V → Finset ℕ) :
    SimpleGraph {c : V → ℕ // IsLColouring G L c} where
  Adj a b := ∃ v, a.1 v ≠ b.1 v ∧ ∀ u, u ≠ v → a.1 u = b.1 u
  symm := ⟨fun _ _ ⟨v, h1, h2⟩ => ⟨v, Ne.symm h1, fun u hu => (h2 u hu).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h1, _⟩ => h1 rfl⟩

/-- The matching number of `G`: the largest number of edges with pairwise disjoint endpoints. -/
noncomputable def matchingNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ e : Fin k → V × V, (∀ i, G.Adj (e i).1 (e i).2) ∧
    ∀ i j, i ≠ j →
      (e i).1 ≠ (e j).1 ∧ (e i).1 ≠ (e j).2 ∧ (e i).2 ≠ (e j).1 ∧ (e i).2 ≠ (e j).2}

/-- The List Colouring Reconfiguration Conjecture of arXiv:2204.07928. -/
def ListColouringReconfigurationConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ),
    (∀ v, (G.neighborFinset v).card + 2 ≤ (L v).card) →
      (recolGraph G L).ediam ≤ ((Fintype.card V + matchingNumber G : ℕ) : ℕ∞)

/-- The List Colouring Reconfiguration Conjecture of arXiv:2204.07928 is false. -/
theorem main : ¬ ListColouringReconfigurationConjecture := by
  sorry

end OMA.S_arxiv_2204_07928
