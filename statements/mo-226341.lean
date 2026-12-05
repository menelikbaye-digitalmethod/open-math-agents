import Mathlib

/-!
# Separation property of graphs of bounded tree-width

Source: https://mathoverflow.net/questions/226341

Credit: @max-otc

Claim: if a finite graph G has tree-width at most k, and at most r*m pebbles are placed on its vertices
(multiple pebbles per vertex allowed), then some X with at most (k+1)(m-1) vertices exists such that every
component of G - X carries at most r pebbles.
Conventions: m ≥ 1 (for m = 0 the bound (k+1)(m-1) is negative), r and k are natural numbers.
Tree-width ≤ k is expressed by a tree decomposition with all bags of size at most k+1.
Pebbles are a function p : V → ℕ with total sum at most r*m.
Not stated here: the tree case (first statement of the post) and the proof sketch.
-/

namespace OMA.S_mo_226341

/-- `G` has a tree decomposition of width at most `k`: a tree on `ι` with bags of size at most `k+1`,
covering vertices and edges, such that the nodes containing any given vertex form a connected subtree
(every tree path between two such nodes stays inside them). -/
def HasTreeWidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (T : SimpleGraph ι) (B : ι → Set V),
    T.IsTree ∧
    (∀ v, ∃ t, v ∈ B t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v s t, v ∈ B s → v ∈ B t → ∀ w : T.Walk s t, w.IsPath → ∀ x ∈ w.support, v ∈ B x) ∧
    (∀ t, (B t).ncard ≤ k + 1)

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    HasTreeWidthLE G k → ∀ (r m : ℕ), 1 ≤ m → ∀ p : V → ℕ, (∑ v, p v) ≤ r * m →
    ∃ X : Finset V, X.card ≤ (k + 1) * (m - 1) ∧
      ∀ (v : V) (hv : v ∉ X),
        (∑ᶠ w ∈ {w : {w : V // w ∉ X} |
            (G.induce {x : V | x ∉ X}).Reachable ⟨v, hv⟩ ⟨w.1, w.2⟩}, p w.1) ≤ r := by
  sorry

end OMA.S_mo_226341
