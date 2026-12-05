import Mathlib.Combinatorics.SimpleGraph.LineGraph

namespace OMA.S_mo_157840

open SimpleGraph

-- Heap numbering starts at zero. Edge e joins e / 2 to e + 1.
abbrev TreeVertex (h : ℕ) := Fin (2 ^ (h + 1) - 1)
abbrev TreeEdge (h : ℕ) := Fin (2 ^ (h + 1) - 2)

-- The length parameter counts the new internal vertices on each edge.
abbrev Vertex (h : ℕ) (length : TreeEdge h → ℕ) :=
  TreeVertex h ⊕ (Σ e : TreeEdge h, Fin (length e))

def forward (h : ℕ) (length : TreeEdge h → ℕ) : Vertex h length → Vertex h length → Prop
  | .inl a, .inl b => ∃ e : TreeEdge h, length e = 0 ∧ a.val = e.val / 2 ∧ b.val = e.val + 1
  | .inl a, .inr ⟨e, i⟩ => a.val = e.val / 2 ∧ i.val = 0
  | .inr ⟨e, i⟩, .inl b => b.val = e.val + 1 ∧ i.val + 1 = length e
  | .inr ⟨e, i⟩, .inr ⟨f, j⟩ => e = f ∧ i.val + 1 = j.val

def subdivision (h : ℕ) (length : TreeEdge h → ℕ) : SimpleGraph (Vertex h length) :=
  SimpleGraph.fromRel (forward h length)

-- The unrestricted assertion in the question, with complete binary trees of specified heights.
theorem main : ∀ h : ℕ, ∃ N : ℕ, ∀ (V : Type) (G : SimpleGraph V),
    (∃ length : TreeEdge N → ℕ, subdivision N length ⊑ G) →
    ∃ length : TreeEdge h → ℕ,
      subdivision h length ⊴ G ∨ (subdivision h length).lineGraph ⊴ G := by
  sorry

end OMA.S_mo_157840
