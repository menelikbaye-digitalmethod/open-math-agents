import Mathlib

/-!
# A053033: Numbers which are the average of two primes in more ways than any smaller number.

Source: https://oeis.org/A053033
Credit: @jsnider3

Formalizes the conjectures of Ahmad J. Masad (Dec 09 2019) recorded in A053033:
Conjecture 1: This sequence is infinite.
Conjecture 2: If this sequence is infinite, then for each prime number p > 2, there exists a minimum
sufficiently large number k such that all terms >= k are multiples of p.

Conventions:
* `r n` is the number of ways to write n as the average of two primes, i.e. the number of primes
  p <= q with p + q = 2n (A045917); it counts the primes p <= n with 2n - p prime. The terms are the
  positions of records of r: the positive n with r m < r n for all 0 < m < n. This reproduces the
  listed terms 1, 2, 5, 11, 17, 24, 30, ... (offset 1); there are 133 terms up to 2*10^5, and from
  90 on all of them are multiples of 15.
* Conjecture 1 should follow from known results: the number of pairs of primes p <= q with
  p + q <= 2N grows like N^2/(2 log^2 N), so r is unbounded and has infinitely many records.
  It is included because it is part of the recorded conjecture and the hypothesis of Conjecture 2.
* Conjecture 2 is stated as: for every prime p > 2 there is k such that every term m >= k is
  divisible by p.
-/

namespace OMA.S_oeis_a053033

/-- A045917: the number of ways to write n as the average of two primes. -/
def r (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ (2 * n - p).Prime)).card

/-- n is a term of A053033: r has a record at n. -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → r m < r n

/-- Masad's conjectures recorded in A053033. -/
theorem main : {n : ℕ | IsTerm n}.Infinite ∧
    ∀ p : ℕ, p.Prime → 2 < p → ∃ k : ℕ, ∀ m : ℕ, IsTerm m → k ≤ m → p ∣ m := by
  sorry

end OMA.S_oeis_a053033
