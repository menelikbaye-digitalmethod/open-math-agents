import Mathlib

/-!
# Permutation conjecture for the greedy decimal quotient sequence

Source: https://oeis.org/A265756. Decimal positions are indexed by the
power of ten, with negative indices to the right of the decimal point.
A digit is used only if it lies between two nonzero digits, inclusive.
This omits outer zeroes and keeps any zeroes within the expansion.
-/

namespace OMA.S_oeis_a265756

def quotientDigit (a b : ℕ) (place : ℤ) : ℕ :=
  if 0 ≤ place then (a / (b * 10 ^ place.toNat)) % 10
  else ((a * 10 ^ (-place).toNat) / b) % 10

def HasDigit (a b d : ℕ) : Prop :=
  ∃ place : ℤ, quotientDigit a b place = d ∧
    (∃ lower ≤ place, quotientDigit a b lower ≠ 0) ∧
    (∃ upper ≥ place, quotientDigit a b upper ≠ 0)

def nextChoices (a : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ j ≤ i, m ≠ a j) ∧
    ∀ d ∈ Nat.digits 10 (a i) ++ Nat.digits 10 m, HasDigit (a i) m d}

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ i, IsLeast (nextChoices a i) (a (i + 1))) ∧
      ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  sorry

end OMA.S_oeis_a265756
