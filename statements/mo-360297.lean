import Mathlib

/-! Source: https://mathoverflow.net/questions/360297 -/

namespace OMA.S_mo_360297

open scoped BigOperators

/-- The binary digits of an index encode a vector over the two-element field. -/
def character {n : ℕ} (x y : Fin (2 ^ n)) : ℤ :=
  (-1) ^ ∑ j : Fin n, (if x.val.testBit j.val && y.val.testBit j.val then 1 else 0)

def sign (b : Bool) : ℤ := if b then -1 else 1

def walshNumerator {n : ℕ} (f : Fin (2 ^ n) → Bool) : ℤ :=
  ∑ x, |∑ y, character x y * sign (f y)|

noncomputable def walshNorm {n : ℕ} (f : Fin (2 ^ n) → Bool) : ℝ :=
  (walshNumerator f : ℝ) / (2 ^ n : ℕ)

def hamming {n : ℕ} (f g : Fin (2 ^ n) → Bool) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ g x).card

/-- The uniform lower bound for the gain is a positive constant times
the allowed fraction of changed inputs times the square root of their number. -/
theorem main : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (f : Fin (2 ^ n) → Bool) (δ ε : ℝ),
      walshNorm f = δ * Real.sqrt (2 ^ n : ℕ) →
      0 < ε → ε ≤ 1 - δ →
      ∃ g : Fin (2 ^ n) → Bool,
        (hamming f g : ℝ) ≤ ε * (2 ^ n : ℕ) ∧
        walshNorm f + c * ε * Real.sqrt (2 ^ n : ℕ) ≤ walshNorm g := by sorry

end OMA.S_mo_360297
