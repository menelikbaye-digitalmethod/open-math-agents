import Mathlib

/-!
# A124588: infinitely many twin primes

Source: https://oeis.org/A124588
Credit: @eltociear

A124588 lists the primes p for which q - p <= 2, where q is the next prime after p.

The source says, in its COMMENTS section:

  Consists of 2 together with the lower members of twin primes, A001359. See the latter
  entry for references.

and quotes Soundararajan on what is known in that direction:

  Assuming certain (admittedly difficult) conjectures on the distribution of primes in
  arithmetic progressions, [Goldston-Pintz-Yildirim] prove the existence of infinitely
  many prime pairs that differ at most by 16.

The statement below is the twin prime conjecture, which is the claim that this list is
infinite: there are infinitely many primes p such that p + 2 is also prime. The two sets
agree up to the single term 2: for a prime p the next prime q is p + 2 exactly when p + 2
is prime, and the only way to get q - p = 1 is p = 2, which the source keeps as its first
term; the further terms 3, 5, 11, 17, 29, 41, 59, 71, 101, ... are the lower members of
the twin primes that the source's second comment names.

Nothing here is proved: the statement is the open half of the source's subject, the
existence of infinitely many prime pairs at distance 2, for which the results quoted in the
entry only give pairs at a bounded distance.

Check that the statement is not trivially false: a sieve run here finds 107407 pairs of
primes p, p + 2 with p below 2*10^7, starting 3, 5, 11, 17, 29, 41, 59, 71, 101, 107.
-/

namespace OMA.S_oeis_a124588

theorem main : {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  sorry

end OMA.S_oeis_a124588
