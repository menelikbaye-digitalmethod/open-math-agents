import Mathlib

/-!
# Prime values of a floor of a power

Source: https://mathoverflow.net/questions/463137
Author: Pruthviraj

The strong claim fixes the modulus and remainder and asks for
infinitely many positive inputs. The weak claim allows them to vary
and asks for infinitely many distinct prime outputs. Natural-number
division implements the floor because all inputs are nonnegative.
-/

namespace OMA.S_mo_463137

def value (m r t : ℕ) : ℕ :=
  (m * t + r) ^ m / m

theorem main :
    (∃ m r : ℕ, 2 ≤ m ∧ r < m ∧
      {t : ℕ | 0 < t ∧ Nat.Prime (value m r t)}.Infinite) ∧
    {p : ℕ | Nat.Prime p ∧
      ∃ m r t : ℕ, 2 ≤ m ∧ r < m ∧ p = value m r t}.Infinite := by
  sorry

end OMA.S_mo_463137
