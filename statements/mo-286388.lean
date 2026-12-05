import Mathlib

/-!
# Nonconvex singularly convex cones of symmetric matrices

Source: https://mathoverflow.net/questions/286388 (Denis Serre, CC BY-SA 4.0)

A cone contains zero and is closed under nonnegative scalar multiplication.
The open segment condition is required whenever the difference is singular.
-/

namespace OMA.S_mo_286388

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ K : Set (Mat n),
    (∀ A ∈ K, A.IsSymm) ∧ 0 ∈ K ∧
    (∀ A ∈ K, ∀ t : ℝ, 0 ≤ t → t • A ∈ K) ∧
    ¬ Convex ℝ K ∧
    ∀ A ∈ K, ∀ B ∈ K, (B - A).det = 0 → openSegment ℝ A B ⊆ K := by
  sorry

end OMA.S_mo_286388
