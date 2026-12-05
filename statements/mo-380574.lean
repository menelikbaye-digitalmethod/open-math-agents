import Mathlib
/-! # Milnor's universal bundle as a colimit?
https://mathoverflow.net/questions/380574

A join point has finite barycentric support and a group label precisely at its positive coordinates. A finite stage is the subspace supported in the first N factors. -/
namespace OMA.S_mo_380574
structure J (G : Type) where
  w : ℕ →₀ ℝ
  pos : ∀ i, 0 ≤ w i
  total : w.sum (fun _ t => t) = 1
  label : (i : ℕ) → 0 < w i → G

def top (G : Type) [TopologicalSpace G] : TopologicalSpace (J G) := TopologicalSpace.generateFrom {s | (∃ (i : ℕ) (u : Set ℝ), IsOpen u ∧ s = {x | x.w i ∈ u}) ∨ (∃ (i : ℕ) (u : Set G), IsOpen u ∧ s = {x | ∃ h, x.label i h ∈ u})}
instance (G : Type) [TopologicalSpace G] : TopologicalSpace (J G) := top G

def Stage (G : Type) (n : ℕ) := {x : J G // ∀ i, n ≤ i → x.w i = 0}
instance (G : Type) [TopologicalSpace G] (n : ℕ) : TopologicalSpace (Stage G n) := TopologicalSpace.induced Subtype.val inferInstance

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (s : Set (J G)), IsOpen s ↔ ∀ n, IsOpen ((Subtype.val : Stage G n → J G) ⁻¹' s) := by sorry
end OMA.S_mo_380574
