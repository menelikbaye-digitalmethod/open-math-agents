import Mathlib

namespace OMA.S_mo_201882

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

def VertexTransitive {n : ℕ} (E : Edges n) : Prop :=
  ∀ a b : Fin n, ∃ f : Equiv.Perm (Fin n), f a = b ∧
    ∀ s : Finset (Fin n), s ∈ E ↔ f.finsetCongr s ∈ E

def IsMatching {n : ℕ} (E M : Edges n) : Prop :=
  M ⊆ E ∧ ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b

-- Source https://mathoverflow.net/questions/201882.
-- The bound answers the linear-growth question for hypergraphs with an edge.
-- The edge-free case is listed separately since all its matchings are empty.
theorem main :
    ∀ (n : ℕ) (E : Edges n), (∀ s ∈ E, s.card = 3) → VertexTransitive E →
      E = ∅ ∨ ∃ M : Edges n, IsMatching E M ∧ n ≤ 9 * M.card := by sorry

end OMA.S_mo_201882
