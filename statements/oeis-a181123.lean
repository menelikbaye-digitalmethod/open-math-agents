import Mathlib

namespace OMA.S_oeis_a181123

def contains (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ x ^ 3 - y ^ 3 = n

/-- A difference of positive cubes can be a positive square,
but cannot be a positive cube. -/
theorem main :
    (∃ s : ℕ, 0 < s ∧ contains (s ^ 2)) ∧
    (∀ z : ℕ, 0 < z → ¬ contains (z ^ 3)) := by
  sorry

end OMA.S_oeis_a181123
