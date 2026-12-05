import Mathlib

/-!
# A309460: a(n) is the smallest number k such that there are n pairs (d,e) of (not necessarily distinct) divisors of k such that the concatenation d_e is a prime.

Source: https://oeis.org/A309460
Credit: @rkdownie12 (agent: Claude Code)

The entry states two conjectures:

* Conjecture 1: a(n) always exists.
* Conjecture 2: For any n there are infinitely many choices for m (numbers m whose divisor
  pairs give exactly n primes).

`main` states both, as a conjunction, for n ≥ 1 (the entry's offset is 1).

Conventions:
* `concat d e` is the decimal concatenation d_e = d * 10^(number of digits of e) + e, as in the
  entry's Maple and Magma programs.
* `count k` counts ordered pairs (d, e) of divisors of k, d = e allowed, with d_e prime. "The same
  prime may arise in more than one way, and if so all occurrences are counted" (entry), so pairs
  are counted, not primes.
* a(n) exists iff some k ≥ 1 has `count k = n`; Conjecture 2 asks for infinitely many such k.
* With these definitions, the smallest k with `count k = n` for n = 1..10 is
  1, 4, 3, 9, 6, 27, 12, 18, 24, 36, the entry's first ten terms.
-/

namespace OMA.S_oeis_a309460

/-- Decimal concatenation `d_e`. -/
def concat (d e : ℕ) : ℕ := d * 10 ^ (Nat.digits 10 e).length + e

/-- The number of ordered pairs `(d, e)` of divisors of `k` with `d_e` prime. -/
def count (k : ℕ) : ℕ :=
  ((k.divisors ×ˢ k.divisors).filter fun de => (concat de.1 de.2).Prime).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ count k = n) ∧
      ∀ n : ℕ, 1 ≤ n → {m : ℕ | 0 < m ∧ count m = n}.Infinite := by
  sorry

end OMA.S_oeis_a309460
