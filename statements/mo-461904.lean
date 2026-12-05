import Mathlib

namespace OMA.S_mo_461904

/-- A standard-natural model of the theory T′ in MathOverflow 461904 that
witnesses its second conjecture. The additive and order reduct is the ordinary
rationals with the ordinary natural-number subset, so both induction schemes
hold for every predicate, including those definable using the new product. -/
theorem main :
    ∃ m : ℚ → ℚ → ℚ,
      (∀ x, m x 1 = x) ∧
      (∀ x y, m x y = m y x) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      (∀ a b : ℕ, ∃ c : ℕ, m a b = c) ∧
      (∀ x, m x 2 = x + x) ∧
      (∀ x : ℚ, ∃ y : ℚ, x = y + y) ∧
      (∀ x y z, x < y → 0 < z → m x z < m y z) ∧
      (∀ x, ∃ k c : ℕ, 0 < k ∧ (m x k = c ∨ m x k + c = 0)) ∧
      (∃ x, m x 3 ≠ x + x + x) := by
  sorry

end OMA.S_mo_461904
