import Mathlib

/-!
# A350543: infinitely many first elements of five successive twin prime pairs spanning 48

Source: https://oeis.org/A350543
Credit: @eltociear

A350543 lists the twin primes x that are the first and whose translate x + 48 is the last of
five successive twin prime pairs; x is written as the average of its pair, so x - 1 and x + 1
are the twin primes themselves.

The source places the sequence among its companions, in its COMMENTS section:

  Twin primes x such that x is the first and x+d the last of m successive twins. ... m d
  ... 3 18 A350541 ... 4 30 A350542 ... 5 48 A350543

and measures it against the prime k-tuple conjecture:

  As there are only 31 terms < 10^11, the accordance with the k-tuple conjecture is not very
  good, see links k-tuple conjecture and A350541, Test of the k-tuple conjecture.

The statement below is the infinitude that the k-tuple conjecture predicts for this pattern:
infinitely many averages x of twin primes such that x + 48 is again an average of twin primes
and exactly five twin prime averages lie in the closed interval from x to x + 48, which is
what makes x the first and x + 48 the last of five successive pairs. The count of exactly
five is written with the set of averages in that interval and its cardinality.

The offsets of the three interior averages are not fixed: the source's first term
x = 12 has them at 18, 30, 42 (offsets 6, 18, 30) and its second term x = 3919212 has them
at 3919218, 3919242, 3919248 (offsets 6, 30, 36), which is the kind of variation the source's
table of relative frequencies of the eight types of quintuples describes. The statement
therefore counts the averages in the interval instead of fixing where they fall.

Check that the statement is not trivially false: a run here over all twin prime averages
below 10^8 finds exactly the source's two terms 12 and 3919212, with offsets 0, 6, 18, 30, 48
and 0, 6, 30, 36, 48 respectively, and no other interval of 48 contains five of them.
-/

namespace OMA.S_oeis_a350543

def twinAverage (t : ℕ) : Prop := Nat.Prime (t - 1) ∧ Nat.Prime (t + 1)

theorem main :
    {x : ℕ | twinAverage x ∧ twinAverage (x + 48) ∧
      {y : ℕ | twinAverage y ∧ x ≤ y ∧ y ≤ x + 48}.ncard = 5}.Infinite := by
  sorry

end OMA.S_oeis_a350543
