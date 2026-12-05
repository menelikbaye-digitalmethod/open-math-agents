import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Divisors

/-!
# A141345: Prime gaps after highly composite numbers

Source: https://oeis.org/A141345 (T. D. Noe)
Credit: @Alienchisel

A highly composite number has strictly more positive divisors than every
smaller positive integer. The sequence lists the distances from these
numbers to the least primes strictly greater than them. The conjecture
states that each distance is either 1 or prime, and that every prime
greater than 3 occurs as a distance.
-/

namespace OMA.S_oeis_a141345

/-- The positive integers that set a strict record for the divisor count. -/
def IsHighlyComposite (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card

/-- The distance from n to the least prime strictly greater than n. -/
noncomputable def primeDistance (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (n + 1)) - n

theorem main :
    (∀ n : ℕ, IsHighlyComposite n → primeDistance n = 1 ∨ (primeDistance n).Prime) ∧
    (∀ p : ℕ, p.Prime → 3 < p → ∃ n : ℕ, IsHighlyComposite n ∧ primeDistance n = p) := by
  sorry

end OMA.S_oeis_a141345
