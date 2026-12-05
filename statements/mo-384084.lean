import Mathlib

/-!
The question asks for Helly-type theorems in infinite-dimensional spaces. This file states
Helly's theorem in ℝᵈ that they would extend: if finitely many convex sets, at least d + 1 of
them, are such that every d + 1 of them have a common point, then all of them have a common point.

Source: https://mathoverflow.net/questions/384084
-/

namespace OMA.S_mo_384084

/-- Helly's theorem in ℝᵈ. -/
theorem main : ∀ (d : ℕ) (ι : Type) (F : ι → Set (EuclideanSpace ℝ (Fin d))) (s : Finset ι),
    d + 1 ≤ s.card → (∀ i ∈ s, Convex ℝ (F i)) →
    (∀ I ⊆ s, I.card = d + 1 → (⋂ i ∈ I, F i).Nonempty) → (⋂ i ∈ s, F i).Nonempty := by
  sorry

end OMA.S_mo_384084
