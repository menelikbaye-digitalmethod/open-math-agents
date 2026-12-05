import Mathlib

namespace OMA.S_mo_171693

/-- Cells and their labels are both tuples of length n on k symbols. -/
def HasCube (n k : ℕ) : Prop :=
  ∃ f : (Fin n → Fin k) → (Fin n → Fin k),
    Function.Bijective f ∧
    ∀ (i : Fin n) (x y : Fin n → Fin k), x i ≠ y i →
      (∀ j, j ≠ i → x j = y j) → ∀ c, f x c ≠ f y c

theorem main : ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ (n, k) ≠ (2, 6) ∧ ¬ HasCube n k := by
  sorry

end OMA.S_mo_171693
