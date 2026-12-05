import Mathlib

/-!
# A277272: a(n+1) is the smallest number not already in the sequence whose sum of prime factors (with repetition) shares a factor with the sum of the prime factors of a(n); a(1)=2.

Source: https://oeis.org/A277272
Credit: @ivillar

Status: false as stated (counterexample: a(95) = 23 while 19 first appears at a(162); the
entry records this, Jon E. Schoenfield, Nov 05 2016), kept as the target of a disproof.

Conjecture (David James Sycamore, Oct 08 2016), in the comments of A277272:
Conjecture: The sequence is a permutation of the natural numbers >1, in which composite terms
appear once only (in irregular fashion) and the primes arise in their natural order. Immediately
following the appearance of any prime p>3 the next term is q*(2^r) where q is the largest prime
less than p, and r is the unique integer such that p=q+(2*r).
The entry adds: The above conjecture fails at a(95)=23, which appears before a(162)=19.

A277272 (offset 1): data 2, 4, 8, 3, 9, 14, 20, 24, 26, 5, 6, 21, 15, 16, 18, 25, 30, 32, 33, 7,
10, 12, 38, 27, 35, ...

Formalization notes:
* sopfr(k) is the sum of the prime factors of k with repetition, `(Nat.primeFactorsList k).sum`.
  The candidates are the numbers k ≥ 2: the programs of the entry never consider 1 (whose sopfr
  is 0, so that 1 would share every factor), and 1 is not a term. "Shares a factor" is
  gcd > 1. From the current term x and the list `used` of the terms so far, the step takes the
  least k ≥ 2 not in `used` with gcd(sopfr(k), sopfr(x)) > 1 (`Good`, `Nat.find`; the value
  (0, used) when there is none is only a placeholder). `st n` is (a(n+1), [a(n+1), ..., a(1)]),
  and a(n) = (st (n-1)).1 for n ≥ 1 (index 0 is not used). This reproduces the data (n = 1..76).
* The conjecture is stated as a conjunction: (1) the sequence is a permutation of the numbers
  > 1 (all terms are ≥ 2, no term appears twice, which covers "composite terms appear once
  only", and every number ≥ 2 appears); (2) the primes arise in their natural order: if a(i)
  and a(j) are primes and a(i) < a(j) then i < j; (3) if a(n) = p is a prime > 3 and q is the
  largest prime less than p, then a(n+1) = q*2^r with r = (p - q)/2 (p and q are odd, so this
  is the unique r with p = q + 2r).
-/

namespace OMA.S_oeis_a277272

/-- The sum of the prime factors of k, with repetition. -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- k ≥ 2 is not among the earlier terms `used` and sopfr(k) shares a factor with sopfr(x). -/
def Good (x : ℕ) (used : List ℕ) (k : ℕ) : Prop :=
  2 ≤ k ∧ k ∉ used ∧ 1 < Nat.gcd (sopfr k) (sopfr x)

open Classical in
/-- One step: the least good k. -/
noncomputable def step (s : ℕ × List ℕ) : ℕ × List ℕ :=
  if h : ∃ k, Good s.1 s.2 k then (Nat.find h, Nat.find h :: s.2) else (0, s.2)

/-- `st n` = (a(n+1), the terms a(n+1), ..., a(1)). -/
noncomputable def st : ℕ → ℕ × List ℕ
  | 0 => (2, [2])
  | n + 1 => step (st n)

/-- A277272(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (st (n - 1)).1

/-- The conjecture of the entry. -/
theorem main :
    ((∀ n, 1 ≤ n → 2 ≤ a n) ∧ (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
      (∀ m, 2 ≤ m → ∃ n, 1 ≤ n ∧ a n = m)) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) ∧
    (∀ n q, 1 ≤ n → (a n).Prime → 3 < a n → q.Prime → q < a n →
      (∀ q', q'.Prime → q' < a n → q' ≤ q) → a (n + 1) = q * 2 ^ ((a n - q) / 2)) := by
  sorry

end OMA.S_oeis_a277272
