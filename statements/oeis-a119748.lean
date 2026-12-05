import Mathlib

/-!
# A119748: finitely many nonsquare numbers that are not a prime plus a power

Source: https://oeis.org/A119748
Credit: @eltociear

A119748 lists the numbers that are not the sum of a prime and a nontrivial positive power
b^e with e >= 2. Its DATA begins 1, 2, 5, 1549, 1771561.

The source states, in its COMMENTS section:

  Hardy & Littlewood's Conjecture H implies that there are finitely many nonsquare terms in
  this sequence.

The statement below is that conclusion: the set of numbers m that are not squares and are
not p + b^e for a prime p and a power b^e with 1 <= b and 2 <= e is finite. The source
derives it from Conjecture H of Hardy and Littlewood, and the entry keeps the conclusion
itself, which is the assertion its DATA line is evidence for.

The exponent bound 2 <= e says the power is nontrivial, i.e. not a first power. The base 1
is allowed, and the source's DATA requires it: 3 = 2 + 1, 4 = 3 + 1, 8 = 7 + 1 and
24 = 23 + 1 are sums of a prime and the power 1 = 1^2, and none of them is in the DATA. Bases
b that are themselves perfect powers are not excluded, because b^e = (b')^(e') covers such a
value with a different base and exponent, so they add no number to the set. The 1 of the DATA
line is a square and 1771561 = 11^6 = (11^3)^2 is a square too, so both are among the square
terms that the finiteness claim leaves out.

Check that the statement is not trivially false: a sieve run here computes the terms below
2*10^6 as 1, 2, 5, 1549, 1771561, exactly the source's DATA, and only 2, 5 and 1549 of them
are not squares.
-/

namespace OMA.S_oeis_a119748

theorem main :
    {m : ℕ | (¬ ∃ s : ℕ, s * s = m) ∧ ¬ (∃ p b e : ℕ, Nat.Prime p ∧ 1 ≤ b ∧ 2 ≤ e ∧ p + b ^ e = m)}.Finite := by
  sorry

end OMA.S_oeis_a119748
