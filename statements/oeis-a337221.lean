import Mathlib

/-!
# A337221: Starts of record-length sequences of primes under x ↦ (3x + 1) / 2

Source: https://oeis.org/A337221

Dickson's conjecture implies there are arbitrarily long chains of primes under iteration of
`x ↦ (3*x + 1) / 2` (so the sequence of record-length starting primes is infinite).
-/

namespace OMA.S_oeis_a337221

def step (x : ℕ) : ℕ := (3 * x + 1) / 2

theorem main :
    ∀ L : ℕ, ∃ p : ℕ, (∀ i < L, (step^[i] p).Prime) ∧ (∀ i, i + 1 < L → Odd (step^[i] p)) := by
  sorry

end OMA.S_oeis_a337221
