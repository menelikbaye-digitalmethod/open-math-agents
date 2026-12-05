import Mathlib

/-!
# OEIS A362466

[Source](https://oeis.org/A362466). See also [A362465](https://oeis.org/A362465).

A362465 takes the least length, at least two, of a block of consecutive primes that can
sum to a given target after assigning a sign to each prime. The conjecture that the
inverse entry is `-1` at every even length above 4 says those lengths are never minimal.
The primes in a block are indexed from zero, so a block starting at index zero includes 2.
-/

namespace OMA.S_oeis_a362466

/-- A block of `len` consecutive primes can reach `target` by a choice of signs. -/
def HasSignedPrimeSum (target len : ℕ) : Prop :=
  2 ≤ len ∧ ∃ i : ℕ, ∃ signs : Fin len → ℤ,
    (∀ j, signs j = 1 ∨ signs j = -1) ∧
      (∑ j : Fin len, signs j * (Nat.nth Nat.Prime (i + j.val) : ℤ)) = (target : ℤ)

/-- No even length greater than 4 is the shortest representation of any target. -/
theorem main :
    ∀ len : ℕ, 4 < len → Even len → ∀ target : ℕ,
      ¬ IsLeast {k : ℕ | HasSignedPrimeSum target k} len := by
  sorry

end OMA.S_oeis_a362466
