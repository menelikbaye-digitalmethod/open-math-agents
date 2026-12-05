import Mathlib

/-!
# OEIS A334543: First occurrences of gaps between primes 6k - 1: gap sizes

Source: https://oeis.org/A334543
Credit: Sudharsan Rajendiran

A334543 lists, in order of first occurrence, the distinct gaps `q - p` between consecutive primes
`p < q` of the form 6k - 1 (that is, primes congruent to `5` modulo `6`, with no prime congruent
to `5` modulo `6` strictly between them). The entry conjectures that the sequence is a
permutation of all positive multiples of `6`.

Conventions: since the sequence lists each gap exactly once, at its first occurrence, it is a
permutation of the positive multiples of `6` exactly when the set of all such gaps equals the set
of positive multiples of `6`; we state the conjecture in this set form.
-/

namespace OMA.S_oeis_a334543

/-- `p < q` are consecutive primes congruent to `5` modulo `6`. -/
def ConsecPrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p % 6 = 5 ∧ q % 6 = 5 ∧ p < q ∧
    ∀ m, p < m → m < q → m.Prime → m % 6 ≠ 5

/-- The set of terms of A334543: all gaps between consecutive primes congruent to `5` mod `6`. -/
def gaps : Set ℕ := {g | ∃ p q, ConsecPrimes p q ∧ g = q - p}

theorem main : gaps = {g | 0 < g ∧ 6 ∣ g} := by
  sorry

end OMA.S_oeis_a334543
