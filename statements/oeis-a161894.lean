import Mathlib

/-!
# A161894: Small factors of some highly composite numbers

Source: https://oeis.org/A161894

Definition (from the entry, Peter Luschny, Jun 21 2009): Let p(n) be the product of the
first n primes (primorial A002110); then c(n) = a(n)*p(n) is the unique number such that
every other number smaller than c(n) has fewer divisors and all c(k) with k < n have fewer
distinct factors than c(n). (tau(n) and littleomega(c(n)) increase simultaneously to a new
record.) The example section lists the corresponding highly composite numbers
c(1), c(2), ... = 2, 6, 60, 840, 27720, 720720, 36756720, ...

Conjecture (from the example section of the entry, immediately after that list):
For n > 1 this sequence is conjectured to be a subsequence of A161812.

A161812: Numbers with decreasing but not strictly decreasing prime signature, that is,
all numbers of the form 2^k1*3^k2*...*p_n^kn where k1 >= k2 >= ... >= kn, and the equality
sign occurs at least once.

Formalization notes.
* Reading of the conjecture. Taken literally for the terms a(n) the claim is false by the
  entry's own data: a(3) = 2, a(4) = 4, a(5) = 12 and a(7) = 72 = 2^3*3^2 all have strictly
  decreasing prime signature, so they are not in A161812 (which starts 6, 30, 36, 60, ...).
  The sentence follows the list of the corresponding highly composite numbers c(n), and its
  range n > 1 excludes exactly c(1) = 2 (prime signature (1), no equality), while
  c(2) = 6, c(3) = 60, c(4) = 840, c(5) = 27720, ... are all in A161812. So we state the
  intended reading: c(n) is in A161812 for every n > 1.
* `IsHighlyComposite m`: m > 0 and every positive k < m has fewer divisors than m
  (A002182). `IsRecord m`: m >= 2 is highly composite and every highly composite k < m has
  fewer distinct prime factors than m, i.e. tau and littleomega reach a new record
  simultaneously. `c n` is the n-th such number (offset 1, via `Nat.nth`, which is
  0-indexed), so c(1) = 2, c(2) = 6, c(3) = 60, c(4) = 840, matching the entry. The record
  condition is taken against all smaller highly composite numbers, which is the same as
  against the earlier c(k): the largest littleomega among highly composite numbers below m
  is attained at one of the earlier records. `a n` is c(n) divided by the product of the
  first n primes, as in the entry (it is not used in the statement).
* `InA161812 m`: writing e_i for the exponent of the i-th prime (i = 0 for 2) in m, the
  exponents are non-increasing along the primes (so the primes used are an initial segment
  2, 3, ..., p_n and k1 >= k2 >= ... >= kn), and two consecutive positive exponents are
  equal (the equality sign occurs at least once among k1, ..., kn). Numbers 0 and 1 are not
  in it.
-/

namespace OMA.S_oeis_a161894

/-- Highly composite number (A002182): every smaller positive number has fewer divisors. -/
def IsHighlyComposite (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, 0 < k → k < m → k.divisors.card < m.divisors.card

/-- A highly composite number m >= 2 at which the number of distinct prime factors reaches a
new record among the highly composite numbers. -/
def IsRecord (m : ℕ) : Prop :=
  2 ≤ m ∧ IsHighlyComposite m ∧
    ∀ k : ℕ, k < m → IsHighlyComposite k → k.primeFactors.card < m.primeFactors.card

/-- c(n), n >= 1: the n-th record (c(1) = 2, c(2) = 6, c(3) = 60, ...). -/
noncomputable def c (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- a(n) = c(n) / p(n), p(n) the product of the first n primes (the terms of A161894). -/
noncomputable def a (n : ℕ) : ℕ := c n / ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- Membership in A161812: decreasing but not strictly decreasing prime signature. -/
def InA161812 (m : ℕ) : Prop :=
  (∀ i j : ℕ, i ≤ j → m.factorization (Nat.nth Nat.Prime j) ≤ m.factorization (Nat.nth Nat.Prime i)) ∧
    ∃ i : ℕ, 0 < m.factorization (Nat.nth Nat.Prime (i + 1)) ∧
      m.factorization (Nat.nth Nat.Prime (i + 1)) = m.factorization (Nat.nth Nat.Prime i)

theorem main : ∀ n : ℕ, 1 < n → InA161812 (c n) := by
  sorry

end OMA.S_oeis_a161894
