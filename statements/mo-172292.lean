import Mathlib

/-!
# The modulo powers of two conjecture for the Buchstaber–Bunkova recurrence

Source: https://mathoverflow.net/questions/172292
Credit: @marcusbuffett

This states the conjectured congruence for the array a, with the stated exclusion of n = 2.
Rational congruence is expressed by cross multiplication, which is equivalent to reduction
modulo a power of two when both denominators are odd. Terms with a negative subscript have
coefficient zero, so truncated natural subtraction implements those boundary terms.
-/

namespace OMA.S_mo_172292

def recurrence (a : ℕ → ℕ → ℚ) : Prop :=
  a 0 0 = 1 ∧ ∀ i j : ℕ,
    (4 * (i : ℚ) + 6 * j + 1) * (2 * (i : ℚ) + 3 * j) * a i j =
      3 * (j : ℚ) * a (i + 1) (j - 1) -
      2 * (i : ℚ) * a (i - 1) j +
      32 * (i : ℚ) * ((i : ℚ) - 1) * a (i - 2) (j + 1)

def ratCongruent (m : ℕ) (x y : ℚ) : Prop :=
  Int.ModEq (m : ℤ) (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))

theorem main : ∃ a : ℕ → ℕ → ℚ, recurrence a ∧
    ∀ (n i j i₂ j₂ : ℕ), 0 < n → n ≠ 2 →
      Nat.ModEq (2 ^ n) i i₂ → Nat.ModEq (2 ^ n) j j₂ →
      ratCongruent (2 ^ (n + 1)) (a i j) (a i₂ j₂) := by
  sorry

end OMA.S_mo_172292
