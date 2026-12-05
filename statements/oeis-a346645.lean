import Mathlib

/-!
# A346645: infinitely many Mersenne prime exponents that are twin primes

Source: https://oeis.org/A346645
Credit: @eltociear

A346645 lists the exponents p of the Mersenne primes for which p - 2 or p + 2 is prime, so
p is itself half of a pair of twin primes.

The source says, in its COMMENTS section, after recording that p = 5 is the only exponent
with both p - 2 and p + 2 prime:

  As of July 26, 2021, the sequence of Mersenne prime exponents with a twin prime above the
  exponent (A087858) contains 5 terms, whereas the sequence of Mersenne prime exponents with
  a twin prime below the exponent (A297674) contains 12 terms, which is 2.4x as many as the
  former sequence. This is an empirical observation. It is uncertain whether either sequence
  will increase in length, but given that it is conjectured that there are infinitely many
  twin primes, and also conjectured there are an infinite number of Mersenne primes, both
  sequences may increase in length, in which case this sequence might too.

The statement below is that last possibility: the sequence is infinite, that is, infinitely
many p have 2^p - 1 prime and a twin prime at distance two. It is not a consequence of the
two conjectures the entry cites, only the pattern they suggest, and it is written for the
entry's own set: an exponent p of a Mersenne prime is itself prime for p > 1, so the
condition 2^p - 1 prime already places p among the Mersenne prime exponents, and the second
clause is the twin prime condition p - 2 or p + 2 prime.

The source's own terms are 3, 5, 7, 13, 17, 19, 31, 61, 107, 521, 1279, 4423, 110503,
132049, 20996011; 3 belongs because 3 + 2 = 5 is prime, 5 because both 3 and 7 are, and 7
because 7 - 2 = 5 is.

Check that the statement is not trivially false: each of the 15 terms is a known Mersenne
prime exponent, and a primality test here confirms that p - 2 or p + 2 is prime for every
one of them.
-/

namespace OMA.S_oeis_a346645

theorem main :
    {p : ℕ | Nat.Prime (2 ^ p - 1) ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))}.Infinite := by
  sorry

end OMA.S_oeis_a346645
