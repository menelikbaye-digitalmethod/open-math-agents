import Mathlib

/-!
# Permutable primes with two distinct digits in some base

Chai Wah Wu's OEIS sequence A258802 gives the least base in which the nth
prime has at least two different digits and every permutation of those digits
represents a prime. It gives zero when no such base exists. The conjecture
says that this happens precisely at the first two primes, 2 and 3.

Source: https://oeis.org/A258802
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a258802

/-- Every rearrangement of the base-b digits of p evaluates to a prime,
and the representation contains at least two distinct digit values. -/
def GoodBase (p b : ℕ) : Prop :=
  2 ≤ b ∧
    (∃ u ∈ Nat.digits b p, ∃ v ∈ Nat.digits b p, u ≠ v) ∧
    ∀ digits : List ℕ, digits.Perm (Nat.digits b p) → (Nat.ofDigits b digits).Prime

/-- A qualifying base exists precisely for the primes from 5 onwards. -/
theorem main : ∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p) := by
  sorry

end OMA.S_oeis_a258802
