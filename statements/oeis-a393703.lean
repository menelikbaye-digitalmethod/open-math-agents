import Mathlib

/-!
# A393703: Landau's fourth problem, infinitely many primes of the form n^2 + 1

Source: https://oeis.org/A393703
Credit: @eltociear

A393703 records the smallest index at which a palindrome of length n starts inside the
sequence b of the differences between consecutive primes of the form m^2 + 1 (b is
A206400).

The source says, in its COMMENTS section:

  The aim of this sequence is to study the local symmetries of the differences between
  prime numbers of the form m^2+1. ... This research falls within the framework of the
  fourth problem posed by the mathematician Edmund Landau at the 1912 International
  Congress of Mathematicians (Landau, 1912). This problem, still unsolved to this day,
  conjectures the existence of infinitely many prime numbers of the form k^2+1.

The statement below is that fourth problem of Landau, the conjecture the entry's study
takes as its starting point: there are infinitely many n with n^2 + 1 prime. It is the
existence of the primes whose gaps the entry is looking at, and it is what makes the
palindromes it searches for a statement about an infinite sequence rather than a finite
list. The source's own values begin with a(1) = 1, the leading term of a gap sequence that
only exists while such primes are found; the primes themselves are
n^2 + 1 for n = 1, 2, 4, 6, 10, 14, 16, 20, 24, 26, 34, 36, ... (A002496).

Nothing below is proved: the infinitude of the primes n^2 + 1 is Landau's open problem.

Check that the statement is not trivially false: a sieve run here finds 2268 values of n
with n < 30000 for which n^2 + 1 is prime, beginning 1, 2, 4, 6, 10, 14, 16, 20, 24, 26.
-/

namespace OMA.S_oeis_a393703

theorem main : {n : ℕ | Nat.Prime (n ^ 2 + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a393703
