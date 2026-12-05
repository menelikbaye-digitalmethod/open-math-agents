import Mathlib
/-! # Which Topological Spaces are Powers?
Source: https://mathoverflow.net/questions/217873

An internal sufficient condition for a compact Hausdorff space to be a power
of its closed subspace: continuous retractions separate points and every finite
prescription of their values is realized.
-/
namespace OMA.S_mo_217873
theorem main : ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (Y : Set X), IsClosed Y → ∀ (I : Type*)
    (r : I → X → Y), (∀ i, Continuous (r i)) →
    (∀ i (y : Y), r i y = y) →
    (∀ x z, (∀ i, r i x = r i z) → x = z) →
    (∀ (s : Finset I) (v : I → Y), ∃ x, ∀ i ∈ s, r i x = v i) →
    Nonempty (X ≃ₜ (I → Y)) := by sorry
end OMA.S_mo_217873
