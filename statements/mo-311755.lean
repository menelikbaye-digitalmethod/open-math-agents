import Mathlib

/-!
# A convex upper approximation to a linear factor times an exponential

Source: https://mathoverflow.net/questions/311755
Credit: @marcusbuffett

For each reference point the upper approximation is global and attains equality at that point. The weighted sums use the coefficients in the question.
-/

namespace OMA.S_mo_311755

noncomputable def target {m n : ℕ} (α : Fin m → ℝ) (β : Fin n → ℝ)
    (z : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  dotProduct α z.1 * Real.exp (-dotProduct β z.2)

theorem main : ∀ (m n : ℕ) (α : Fin m → ℝ) (β : Fin n → ℝ),
    (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) →
    ∀ z₀ : (Fin m → ℝ) × (Fin n → ℝ),
    ∃ g : ((Fin m → ℝ) × (Fin n → ℝ)) → ℝ,
      ConvexOn ℝ Set.univ g ∧ (∀ z, target α β z ≤ g z) ∧ g z₀ = target α β z₀ := by sorry

end OMA.S_mo_311755
