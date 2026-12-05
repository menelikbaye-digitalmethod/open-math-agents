import Mathlib

/-!
# A276520: Representations by reflected primes

Source: https://oeis.org/A276520
The allowed primes are those of https://oeis.org/A274987.
-/

namespace OMA.S_oeis_a276520

/-- A274987 consists of primes `p` whose balanced-ternary reflection is prime. -/
def IsAllowedPrime (p : ℕ) : Prop :=
  p.Prime ∧ (2 * 3 ^ Nat.log 3 (2 * p - 1) - p).Prime

/-- The sum uses two allowed primes, with the second doubled for odd targets.
The same prime may appear twice. -/
theorem main :
    ∀ n : ℕ, 2551 < n → ∃ p q : ℕ,
      IsAllowedPrime p ∧ IsAllowedPrime q ∧
        n = p + (if Even n then 1 else 2) * q := by
  sorry

end OMA.S_oeis_a276520
