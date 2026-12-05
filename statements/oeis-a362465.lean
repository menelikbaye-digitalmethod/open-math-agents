import Mathlib

namespace OMA.S_oeis_a362465

/-- The `i`-th prime, 0-indexed, so `prime 0 = 2`, `prime 1 = 3`, ... -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- `n` is a sum of `k` consecutive primes `prime i, ..., prime (i+k-1)`,
each taken with a sign `+1` or `-1`. -/
def IsSignedConsecPrimeSum (n : ℤ) (k : ℕ) : Prop :=
  ∃ i : ℕ, ∃ s : Fin k → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
    ∑ j : Fin k, s j * (prime (i + j.val) : ℤ) = n

/-- A362465: least number `k ≥ 2` of consecutive signed primes summing to `n`. -/
noncomputable def a (n : ℤ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ IsSignedConsecPrimeSum n k}

/-- For every positive even `n`, if some two consecutive primes are separated
by a gap of size `n`, then `a(n) = 2`. -/
theorem main : ∀ n : ℕ, 0 < n → Even n →
    (∃ i : ℕ, prime (i + 1) = prime i + n) → a n = 2 := by sorry

end OMA.S_oeis_a362465
