import Mathlib

/-!
# A156284: no power of 2 is a sum of two terms

Source: https://oeis.org/A156284

A156284 (Vladimir Shevelev, Feb 07 2009), %N: From every interval (2^(m-1), 2^m), m >= 3, we remove
primes p for which 2^m-p is a prime that was not removed for smaller values of m; the sequence gives all
remaining odd primes.
%S: 3, 7, 11, 17, 19, 23, 31, 37, 43, 59, 67, 71, 73, 79, 83, 89, 101, 103, 107, 113, 127, ...

Claim (the first sentence of the %C line): Powers of 2 are not expressible as sums of two primes from
this sequence.

The rest of the %C line (the counting function satisfies A(x) = pi(x) - O(x/log^2(x)), and the remarks
on the binary Goldbach conjecture that follow from it) is not formalized here.

Conventions:
- The sieve runs through the steps m = 3, 4, 5, ... in order. At step m it looks at the primes p of the
  open interval (2^(m-1), 2^m) and removes p when 2^m - p is a prime that was not removed at an earlier
  step. A number n > 4 lies in exactly one such interval, so it is examined at exactly one step; the
  numbers n <= 4 (among them the primes 2 and 3) lie in none and are never removed.
- For n in (2^(m-1), 2^m) the number 2^m - n is below 2^(m-1), so it is examined (if at all) only at a
  smaller step: whether it was removed is already settled. This is why the words for smaller values of m
  need no separate condition, and why `Survives n` (n is not removed) can be defined by well-founded
  recursion on n: n survives unless, for the step m >= 3 whose interval contains n, the number 2^m - n is
  a prime that survives. The subtraction 2^m - n is exact, since n < 2^m. The sieve only ever removes
  primes; `Survives n` is used here only for primes n.
- `A156284` is the set of terms: the odd primes that survive. The sequence lists them in increasing
  order; a statement about all pairs of terms does not need that indexing.
- Powers of 2 are the numbers 2^k, k >= 0. The two primes may be equal. The claim is: for every k and
  all terms p and q of the sequence, p + q is not 2^k.
-/

namespace OMA.S_oeis_a156284

/-- `Survives n`: the sieve does not remove `n`. For every step `m ≥ 3` whose interval
`(2^(m-1), 2^m)` contains `n`, it is not the case that `2^m - n` is a prime that was not removed. -/
def Survives (n : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → 2 ^ (m - 1) < n → n < 2 ^ m →
    ¬ ((2 ^ m - n).Prime ∧ Survives (2 ^ m - n))
termination_by n
decreasing_by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- The terms of A156284: the odd primes that the sieve does not remove. -/
def A156284 : Set ℕ := {p | p.Prime ∧ Odd p ∧ Survives p}

theorem main : ∀ k p q : ℕ, p ∈ A156284 → q ∈ A156284 → p + q ≠ 2 ^ k := by
  sorry

end OMA.S_oeis_a156284
