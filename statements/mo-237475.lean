import Mathlib

/-! Source: https://mathoverflow.net/questions/237475 -/

namespace OMA.S_mo_237475

/-- Coordinates on the Heisenberg algebra followed by its dual coordinates. -/
abbrev D := Fin 6 → ℚ

/-- The cotangent bracket of the three-dimensional Heisenberg algebra. -/
def bracket (a b : D) : D :=
  ![0, 0, a 0 * b 1 - b 0 * a 1, a 1 * b 5 - b 1 * a 5,
    b 0 * a 5 - a 0 * b 5, 0]

/-- Evaluation pairing of the two complementary summands. -/
def pairing (a b : D) : ℚ :=
  a 0 * b 3 + a 1 * b 4 + a 2 * b 5 + b 0 * a 3 + b 1 * a 4 + b 2 * a 5

/-- The Heisenberg summand. -/
def Left (a : D) : Prop := a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0

/-- The dual summand. -/
def Right (a : D) : Prop := a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0

/-- The cotangent Lie algebra of the Heisenberg algebra is a nonabelian two-step nilpotent Manin triple. -/
theorem main : (∀ a b c : D, bracket (a + b) c = bracket a c + bracket b c) ∧
  (∀ (q : ℚ) (a b : D), bracket (q • a) b = q • bracket a b) ∧
  (∀ a b : D, bracket a b = -bracket b a) ∧
  (∀ a b c : D, bracket a (bracket b c) = 0) ∧
  (∃ a b : D, bracket a b ≠ 0) ∧
  (∀ a b c : D, pairing (a + b) c = pairing a c + pairing b c) ∧
  (∀ (q : ℚ) (a b : D), pairing (q • a) b = q * pairing a b) ∧
  (∀ a b : D, pairing a b = pairing b a) ∧
  (∀ a b c : D, pairing (bracket a b) c = pairing a (bracket b c)) ∧
  (∀ a b : D, Left a → Left b → Left (bracket a b)) ∧
  (∀ a b : D, Right a → Right b → Right (bracket a b)) ∧
  (∀ a : D, ∃ b c : D, Left b ∧ Right c ∧ a = b + c) ∧
  (∀ a : D, Left a ∧ Right a → a = 0) ∧
  (∀ a : D, (∀ b : D, Left b → pairing a b = 0) ↔ Left a) ∧
  (∀ a : D, (∀ b : D, Right b → pairing a b = 0) ↔ Right a) := by sorry

end OMA.S_mo_237475
