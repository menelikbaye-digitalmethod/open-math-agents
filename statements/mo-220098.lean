import Mathlib
/-! # Maximizing a convex bounded function of a PSD matrix
https://mathoverflow.net/questions/220098 -/
namespace OMA.S_mo_220098
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def slice {n m : ℕ} (A : Mat n →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) : Set (Mat n) := {X | X.PosSemidef ∧ A X = b}
def best {n : ℕ} (D : Set (Mat n)) (f : Mat n → ℝ) (X : Mat n) : Prop := X ∈ D ∧ f X ≤ 1 ∧ ∀ Y ∈ D, f Y ≤ 1 → f Y ≤ f X
theorem main : ∀ (n m : ℕ), 0 < n → ∀ (A : Mat n →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) (f : Mat n → ℝ), ConvexOn ℝ {X : Mat n | X.PosSemidef} f → ContinuousOn f {X : Mat n | X.PosSemidef} → (∃! X, best (slice A b) f X) → ∀ X, best (slice A b) f X ↔ X ∈ slice A b ∧ f X ≤ 1 ∧ (f X = 1 ∨ ∀ Y ∈ slice A b, f Y ≤ f X) := by sorry
end OMA.S_mo_220098
