import Mathlib

/-!
# OEIS A059799

Source: https://oeis.org/A059799
Credit: @JensFred

The sequence lists primes n for which n plus the decimal reversal of n is a square.
Mathlib stores the least significant digit first, so reversing the digit list
before applying Nat.ofDigits gives the ordinary decimal reversal. The rule
matches the complete published prefix through 378023, containing 34 primes.
-/

namespace OMA.S_oeis_a059799

def reverseDecimal (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

def IsA059799 (s : Set ℕ) : Prop :=
  ∀ n : ℕ, n ∈ s ↔ Nat.Prime n ∧ ∃ k : ℕ, k ^ 2 = n + reverseDecimal n

theorem main : ∃! s : Set ℕ, IsA059799 s := by
  sorry

end OMA.S_oeis_a059799
