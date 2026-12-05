import Mathlib
/-
# A174682: exceptions to the PIP-Goldbach conjecture

Source: https://oeis.org/A174682

A prime has *prime subscript* if it is the `k`-th prime for a prime
`k`; these are the terms of `A006450`, starting `3, 5, 11, 17, 31`.
The sequence lists the positive integers that are not half-sums
(averages) of two such primes.  Kimberley`s PIP-Goldbach conjecture
asserts that every sufficiently large even number is a sum of two
primes with prime subscripts, equivalently that this exception list is
finite.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize finiteness of the exception set.  An independent sieve
reproduced the 733 published exceptions exactly and found no further
exception up to `600000`.  The body remains `sorry` pending human
review.
-/
namespace OMA.S_oeis_a174682

/-- `primeCount x` is the number of primes at most `x`. -/
noncomputable def primeCount (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 x).filter (fun p => Nat.Prime p)).card

/-- `p` is a prime whose subscript (its position among the primes) is
prime. -/
def isPrimeWithPrimeSubscript (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (primeCount p)

/-- Conjecture: only finitely many positive integers fail to be the
average of two primes with prime subscripts. -/
theorem main :
    Set.Finite {n : ℕ | ¬ ∃ p q : ℕ,
      isPrimeWithPrimeSubscript p ∧ isPrimeWithPrimeSubscript q ∧
        p + q = 2 * n} := by
  sorry

end OMA.S_oeis_a174682
