import Mathlib

/-! # Point of confusion in Topological Representations of Algebras
https://mathoverflow.net/questions/27926
-/
namespace OMA.S_mo_27926
open Set
variable {K M X I : Type*} [Field K] [Field M] [Algebra K M]
def Restricted (A : I → Set X) (F : I → IntermediateField K M) (f : X → M) : Prop := ∀ i x, x ∈ A i → f x ∈ F i

/-- The pointwise formula works for all choices of the closed restriction loci exactly when each prescribed value field is normal over the base. -/
theorem main : ∀ (K M X I : Type*) [Field K] [Field M] [Algebra K M] [IsAlgClosure K M] [Normal K M] [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Nonempty X] (F : I → IntermediateField K M) (_ : ∀ i, separableClosure K M ≤ F i),
  (∀ (A : I → Set X), (∀ i, IsClosed (A i)) → ∀ (g : M ≃ₐ[K] M) (f : X → M), Continuous f → Restricted A F f → Continuous (fun x => g (f x)) ∧ Restricted A F (fun x => g (f x))) ↔ ∀ i, Normal K (F i) := by sorry
end OMA.S_mo_27926
