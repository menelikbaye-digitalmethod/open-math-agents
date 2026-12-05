import Mathlib

open scoped BigOperators

namespace OMA.S_mo_25955

/-- An interval-sum system with integer right-hand sides is feasible over the integers
exactly when it is feasible over the rationals. Endpoints are zero-based and inclusive. -/
theorem main :
    ∀ (n m : ℕ) (a b : Fin m → Fin n) (h : Fin m → ℤ),
      (∀ j, a j ≤ b j) →
      ((∃ x : ℕ → ℤ, ∀ j, ∑ i ∈ Finset.Ico (a j).val ((b j).val + 1), x i = h j) ↔
       (∃ x : ℕ → ℚ, ∀ j, ∑ i ∈ Finset.Ico (a j).val ((b j).val + 1), x i = (h j : ℚ))) := by
  sorry

end OMA.S_mo_25955
