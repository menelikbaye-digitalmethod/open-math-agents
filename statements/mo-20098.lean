import Mathlib

/-! # Simplicial Representations of (Hyper)Graph Complexes
Source: https://mathoverflow.net/questions/20098

A uniform hyperedge is a d-element subset of the fixed n-element vertex set.
A hypergraph is its finite set of hyperedges (ordinary graphs are d = 2).
Faces of the abstract simplex on these hyperedges are precisely such finite sets.
The theorem identifies closure under single-edge deletion with the abstract
simplicial-complex face axiom, for every uniformity d, including d = 2.
-/
namespace OMA.S_mo_20098

abbrev Edge (n d : ℕ) := {s : Finset (Fin n) // s.card = d}

theorem main : ∀ (n d : ℕ) (F : Set (Finset (Edge n d))),
    (∀ G ∈ F, ∀ e ∈ G, G.erase e ∈ F) ↔
    (∀ G ∈ F, ∀ H ⊆ G, H ∈ F) := by
  sorry

end OMA.S_mo_20098
