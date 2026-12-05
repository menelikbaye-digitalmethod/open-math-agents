import Mathlib
/-! # Compactifications for the space of embeddings from a closed subset of the Cantor set to the sphere
https://mathoverflow.net/questions/503433 -/
namespace OMA.S_mo_503433
open Set TopologicalSpace
abbrev S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev E (K : Set (ℕ → Bool)) := {f : C(K,S) // Topology.IsEmbedding f}
noncomputable def record {K : Set (ℕ → Bool)} (f : E K) (c : Compacts K) : Compacts S := c.map f.1 f.1.continuous
noncomputable def move {K : Set (ℕ → Bool)} (h : S ≃ₜ S) (z : Compacts K → Compacts S) (c : Compacts K) : Compacts S := (z c).map h h.continuous
local instance : TopologicalSpace (S ≃ₜ S) := TopologicalSpace.induced (fun h : S ≃ₜ S => (⟨h,h.continuous⟩ : C(S,S))) inferInstance
theorem main : ∀ (K : Set (ℕ → Bool)), IsClosed K → K.Infinite →
    Topology.IsEmbedding (@record K) ∧ IsCompact (closure (range (@record K))) ∧
    T2Space (Compacts K → Compacts S) ∧ Continuous (fun p : (S ≃ₜ S) × (Compacts K → Compacts S) => move p.1 p.2) ∧
    (∀ h : S ≃ₜ S, MapsTo (move h) (closure (range (@record K))) (closure (range (@record K)))) ∧
    (∀ (h : S ≃ₜ S) (f : E K), move h (record f) = record ⟨(⟨h,h.continuous⟩ : C(S,S)).comp f.1, h.isEmbedding.comp f.2⟩) := by sorry
end OMA.S_mo_503433
