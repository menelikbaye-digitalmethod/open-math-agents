import Mathlib

namespace OMA.S_mo_131616

/-- An unconstrained objective in logarithmic coordinates for the system
whose ith equation is xᵢ times the ith row of A applied to x, equal to bᵢ. -/
noncomputable def energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j * Real.exp (y i + y j)) / 2 - ∑ i, b i * y i

/-- For positive symmetric coefficients and positive right-hand side, the
system has a positive solution found by unconstrained minimization, followed
by coordinatewise exponentiation. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      (∀ i j, 0 < A i j) → (∀ i j, A i j = A j i) → (∀ i, 0 < b i) →
      ∃ y : Fin n → ℝ, (∀ z, energy A b y ≤ energy A b z) ∧
        ∀ i, (∑ j, A i j * Real.exp (y i) * Real.exp (y j)) = b i := by
  sorry

end OMA.S_mo_131616
