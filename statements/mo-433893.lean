import Mathlib

/-! # Long exact sequence in Borel-Moore homology
https://mathoverflow.net/questions/433893

On totally disconnected Hausdorff spaces every singular edge is constant,
so its boundary vanishes. Degree zero locally finite singular homology is
therefore the group of locally finite integer weights on points. We test the
necessary surjectivity at degree zero (the degree minus one group is zero),
writing the open complement via an open embedding.
-/
namespace OMA.S_mo_433893

def weights (X : Type) [TopologicalSpace X] : AddSubgroup (X → ℤ) where
  carrier := {f | ∀ K : Set X, IsCompact K → (K ∩ Function.support f).Finite}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg K hK
    apply ((hf K hK).union (hg K hK)).subset
    intro x hx
    by_cases h : f x = 0
    · right
      exact ⟨hx.1, fun e => hx.2 (by change f x + g x = 0; rw [h,e,add_zero])⟩
    · exact Or.inl ⟨hx.1,h⟩
  neg_mem' := by intro f hf K hK; simpa using hf K hK

theorem main : ∀ (X U : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [TopologicalSpace U]
    (i : U → X), Topology.IsOpenEmbedding i →
    ∃ r : weights X →+ weights U, Function.Surjective r := by sorry
end OMA.S_mo_433893
