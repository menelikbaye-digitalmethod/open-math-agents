import Mathlib

/-!
# A308040: Numbers k such that k - prevprime(k-1) is prime where prevprime(n) is the largest prime < n.

Source: https://oeis.org/A308040
Credit: @sobrien032

"If Goldbach's conjecture is true, the sequence contains an even number k iff there exists a Goldbach partition of k that includes the largest prime < k - 1. This sequence agrees with A014091 (numbers that are the sum of two primes) up to k = 96, but does not include 98 since the largest prime strictly below 97 is 89, which is paired with 9 (and thus, not a Goldbach partition)."

A308040 (Wesley Ivan Hurt, 2019) and A014091 list their members in increasing order. Both
have OEIS offset `1,1` and first term 4. The first offset starts the enumeration at index 1.
The second says the first term already exceeds 1 in magnitude. The claim is about values `k`,
so we use membership predicates for both sequences.

`IsPrevPrime n p` says `p` is the largest prime strictly below `n`. Membership in A308040
requires this predecessor at `n = k - 1` to exist and `k - p` to be prime. For `k < 4` no
such predecessor exists, in agreement with the entry's Mathematica range starting at 4.
For a predecessor witness, `p < k - 1` ensures that natural subtraction gives the usual
integer difference `k - p`. The comparison with A014091 includes all natural values through
96, inclusive. A014091 membership allows sums of two equal primes.

A Goldbach partition is an unordered pair of primes summing to an even number, with equal
primes allowed. To express a partition containing `p`, put `p` first. Goldbach's conjecture
is the usual assertion for all even integers greater than 2. The Goldbach hypothesis applies
to the first sentence. The finite comparison and the explanation of 98 are unconditional.

The entry separately states that every odd `k ≥ 5` for which `k - 2` is prime is a member.
That comment is outside the quoted board statement.
-/

namespace OMA.S_oeis_a308040

/-- The largest prime strictly less than `n`. -/
def IsPrevPrime (n p : ℕ) : Prop :=
  p.Prime ∧ p < n ∧ ∀ q < n, q.Prime → q ≤ p

/-- Membership in OEIS A308040. -/
def A308040 (k : ℕ) : Prop :=
  ∃ p, IsPrevPrime (k - 1) p ∧ (k - p).Prime

/-- Two prime summands, allowing repetition. -/
def PrimePair (k p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p + q = k

/-- Membership in OEIS A014091. -/
def A014091 (k : ℕ) : Prop :=
  ∃ p q, PrimePair k p q

/-- A Goldbach partition of `k` with one summand equal to `p`. -/
def GoldbachPartitionUsing (k p : ℕ) : Prop :=
  Even k ∧ ∃ q, PrimePair k p q

/-- The strong Goldbach conjecture. -/
def Goldbach : Prop :=
  ∀ k : ℕ, 2 < k → Even k → A014091 k

theorem main :
    (Goldbach → ∀ k : ℕ, Even k →
      (A308040 k ↔ ∃ p, IsPrevPrime (k - 1) p ∧ GoldbachPartitionUsing k p)) ∧
    (∀ k : ℕ, k ≤ 96 → (A308040 k ↔ A014091 k)) ∧
    IsPrevPrime 97 89 ∧ (98 : ℕ) - 89 = 9 ∧ ¬ (9 : ℕ).Prime ∧ ¬ A308040 98 := by
  sorry

end OMA.S_oeis_a308040
