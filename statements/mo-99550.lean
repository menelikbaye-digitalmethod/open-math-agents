import Mathlib

/-! Littlewood-Richardson coefficients for SO(2n+1).
Source: https://mathoverflow.net/questions/99550 -/

namespace OMA.S_mo_99550

/-- The type B rank-two alphabet, written explicitly for the specialization
used here. -/
def letters : Finset ℤ := {-2, -1, 0, 1, 2}

/-- Ordered pairs in the alphabet satisfying the one-row condition, with the
pair of adjacent zeroes excluded. -/
def rows : Finset (ℤ × ℤ) :=
  (letters ×ˢ letters).filter (fun p => p.1 ≤ p.2 ∧ p ≠ (0, 0))

/-- The type B rank-two Weyl dimension product, with strict pairs in
its first product. -/
def dimB2 (x y : ℚ) : ℚ :=
  (((x + 3/2)^2 - (y + 1/2)^2) / ((3/2 : ℚ)^2 - (1/2)^2)) *
  ((x + 3/2) / (3/2)) * ((y + 1/2) / (1/2))

def omegaOne : ℚ × ℚ := (1, 0)

theorem main :
    (∀ p q : ℕ, 1 ≤ p → p ≤ 1 → 1 ≤ q → q ≤ 1 → ¬ p ≠ q) ∧
    rows.card = 14 ∧
    (2 • omegaOne : ℚ × ℚ) = (2, 0) ∧
    dimB2 ((2 • omegaOne : ℚ × ℚ).1) ((2 • omegaOne : ℚ × ℚ).2) = 14 ∧
    dimB2 1 1 = 10 := by sorry

end OMA.S_mo_99550
