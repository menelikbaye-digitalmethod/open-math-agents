import Mathlib
/-! # Definitions of formal schemes
https://mathoverflow.net/questions/362926

Compare the classes of defining topological rings. A common generalized affine formal spectrum uses a complete separated linearly topologized ring (the limit ring of its discrete quotients by open ideals). -/
namespace OMA.S_mo_362926
open Filter Topology
 def LinearBasis (R : Type) [CommRing R] [TopologicalSpace R] : Prop := ∀ U ∈ 𝓝 (0 : R), ∃ I : Ideal R, IsOpen (I : Set R) ∧ (I : Set R) ⊆ U
 def ProfiniteAlg (k R : Type) [Field k] [CommRing R] [Algebra k R] [TopologicalSpace R] : Prop := ∀ U ∈ 𝓝 (0 : R), ∃ I : Ideal R, IsOpen (I : Set R) ∧ (I : Set R) ⊆ U ∧ FiniteDimensional k (R ⧸ I)
 def AdmissibleBasis (R : Type) [CommRing R] [TopologicalSpace R] : Prop := LinearBasis R ∧ ∃ I : Ideal R, IsOpen (I : Set R) ∧ ∀ U ∈ 𝓝 (0 : R), ∃ n : ℕ, ((I ^ n : Ideal R) : Set R) ⊆ U
 theorem main : (∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [T2Space R] [CompleteSpace R], ProfiniteAlg k R → LinearBasis R) ∧ (∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [T2Space R] [CompleteSpace R], AdmissibleBasis R → LinearBasis R) ∧ ¬ (∀ (k R : Type) [Field k] [CommRing R] [Algebra k R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [T2Space R] [CompleteSpace R], ProfiniteAlg k R → AdmissibleBasis R) := by sorry
end OMA.S_mo_362926
