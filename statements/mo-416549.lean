import Mathlib

/-! Source: https://mathoverflow.net/questions/416549 -/

namespace OMA.S_mo_416549

/-- The convergent-sequence compactification of the natural numbers is the unique countably infinite compact Hausdorff space with exactly one nonisolated point. -/
theorem main : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Countable X] [Infinite X],
  Nonempty (X ≃ₜ OnePoint ℕ) ↔ ∃ p : X, ∀ x : X, IsOpen ({x} : Set X) ↔ x ≠ p := by sorry

end OMA.S_mo_416549
