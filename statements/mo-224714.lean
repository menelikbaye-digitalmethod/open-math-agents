import Mathlib

namespace OMA.S_mo_224714

def treePart {A B : Type} (a : A) : Set (A ⊕ B) :=
  {v | v = Sum.inl a ∨ v.isRight}

/-- Source: https://mathoverflow.net/questions/224714
Every complete bipartite graph with a nonempty left side admits the requested
partition: take one left vertex together with every right vertex as the tree
part, and put the remaining left vertices in the independent part. This is
an example family; the general characterization and planarity are not proved. -/
theorem main : ∀ (A B : Type) (a : A),
    ((completeBipartiteGraph A B).induce (treePart a)).IsTree ∧
    (∀ x ∉ treePart a, ∀ y ∉ treePart a,
      ¬ (completeBipartiteGraph A B).Adj x y) := by
  sorry

end OMA.S_mo_224714
