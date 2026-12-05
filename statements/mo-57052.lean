import Mathlib

open Matrix
open scoped Matrix

namespace OMA.S_mo_57052

/-- In orthonormal coordinates, the squared norm is the dot product with itself. -/
def DetectsOrthogonality (n : ℕ) (W : Finset (Fin n → ℝ)) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) ℝ,
    (∀ x ∈ W, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ x) → Tᵀ * T = 1

/-- The minimum number of vectors detecting orthogonality in a real
inner-product space of dimension n is n plus n choose 2.
Source: https://mathoverflow.net/questions/57052 -/
theorem main :
    ∀ n : ℕ,
      (∃ W : Finset (Fin n → ℝ), DetectsOrthogonality n W ∧ W.card = n + n.choose 2) ∧
      (∀ W : Finset (Fin n → ℝ), DetectsOrthogonality n W → n + n.choose 2 ≤ W.card) := by
  sorry

end OMA.S_mo_57052
