import Mathlib

/-!
# OEIS A098216

A098216 consists of positive nonprimes whose cototient is a decimal repdigit.
Robert Israel's July 26, 2025 comment connects odd repdigits to Goldbach pairs:
when distinct primes sum to k + 1, their product has cototient k.

The statement records the exact domain of the existence claim. Goldbach applies
from 4 onward, so among positive odd repdigits the only exception is 1.
The membership assertion applies to every distinct-prime representation.

Source: https://oeis.org/A098216
-/

namespace OMA.S_oeis_a098216

def repdigit (n : ℕ) : Prop :=
  ∃ d : ℕ, d < 10 ∧ ∀ x ∈ Nat.digits 10 n, x = d

def isTerm (n : ℕ) : Prop :=
  0 < n ∧ ¬ n.Prime ∧ repdigit (n - n.totient)

def goldbach : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem main : goldbach → ∀ k : ℕ, Odd k → repdigit k →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k + 1) ↔ k ≠ 1) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p + q = k + 1 → p ≠ q →
      p * q - (p * q).totient = k ∧ isTerm (p * q)) := by
  sorry

end OMA.S_oeis_a098216
