import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

namespace OMA.S_oeis_a188268

-- OEIS A188268. Goldbach's conjecture, as stated there: every even integer
-- greater than 2 is the sum of two primes.
theorem main :
    ∀ n : ℕ, Even n → 2 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  sorry

end OMA.S_oeis_a188268
