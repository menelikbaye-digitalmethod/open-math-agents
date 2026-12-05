import Mathlib

/-!
# OEIS A300012

[Source](https://oeis.org/A300012)

A tour is a permutation of the positive integers in which one multiplies or divides
by a prime at each step. A300012 chooses the tour with lexicographically least inverse
under the bound that at position `n ≥ 1` every prime factor of the value is at most
the `n`-th prime. The two conjectures in the comments say that the lexicographically
least inverse exists without the bound and still produces the same tour.

A permutation of `ℕ` encodes this tour with 0-based indices and with every value
shifted down by one, so the represented value at position `i + 1` is `tour i + 1`.
-/

namespace OMA.S_oeis_a300012

/-- Each pair of adjacent represented values differs by a prime factor. -/
def IsPrimeTour (tour : Equiv.Perm ℕ) : Prop :=
  ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧
    (tour (i + 1) + 1 = (tour i + 1) * p ∨
      tour i + 1 = (tour (i + 1) + 1) * p)

/-- The original prime bound at each position. -/
def SatisfiesPrimeBound (tour : Equiv.Perm ℕ) : Prop :=
  ∀ i p : ℕ, p.Prime → p ∣ tour i + 1 → p ≤ Nat.nth Nat.Prime i

/-- The inverse is lexicographically least among inverses of all prime tours. -/
def IsLeastInverse (tour : Equiv.Perm ℕ) : Prop :=
  ∀ other : Equiv.Perm ℕ, IsPrimeTour other →
    ∀ k : ℕ, (∀ j : ℕ, j < k → tour.symm j = other.symm j) →
      tour.symm k ≤ other.symm k

/-- A least inverse among all prime tours exists and its tour satisfies the original bound. -/
theorem main :
    ∃ tour : Equiv.Perm ℕ, IsPrimeTour tour ∧ SatisfiesPrimeBound tour ∧ IsLeastInverse tour := by
  sorry

end OMA.S_oeis_a300012
