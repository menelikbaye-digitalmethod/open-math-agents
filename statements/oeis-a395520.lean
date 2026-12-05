import Mathlib

/-!
# A395520: First differences of A036349.

Source: https://oeis.org/A395520
Credit: @rantech-za

A036349 lists the positive integers whose sum of prime factors taken with multiplicity
(sopfr, A001414) is even: 1, 2, 4, 8, 9, 15, ... (offset 1). A395520 is its sequence of
first differences, a(n) = A036349(n+1) - A036349(n) for n >= 1.

The OEIS entry observes that the prime values among the gaps a(k) appear in ascending order
with finitely many exceptions, prime 11 being delayed 1192 gap steps (gap 13 first occurs at
k = 707, gap 11 at k = 1899) and prime 17 being delayed 47205 gap steps (gap 19 first occurs
at k = 60934, gap 17 at k = 108139). So the delay of a prime p is the number of gap steps
between the first occurrence of a larger prime gap value and the first occurrence of p.

Bounded Prime Debt Conjecture (stated in the entry): there is an absolute constant C bounding
all such delays. Equivalently: whenever a gap a(k) equals a prime q, every prime p < q occurs
as a gap a(j) with j <= k + C. (Taking k to be the first occurrence of q gives exactly the
delay bound; a prime p that never occurs as a gap has unbounded delay, and the statement
rightly fails for it.)

Here `a036349 n` is A036349(n+1) (0-indexed `Nat.nth`), and `a n` is A395520(n) for n >= 1.
-/

namespace OMA.S_oeis_a395520

/-- Positive integers whose sum of prime factors with multiplicity is even (A036349). -/
def IsA036349 (m : ℕ) : Prop := 0 < m ∧ Even m.primeFactorsList.sum

/-- `a036349 n` is the (n+1)-th term of A036349, i.e. A036349(n+1) with OEIS offset 1. -/
noncomputable def a036349 (n : ℕ) : ℕ := Nat.nth IsA036349 n

/-- A395520(n) = A036349(n+1) - A036349(n), for n >= 1 (the value at n = 0 is unused). -/
noncomputable def a (n : ℕ) : ℕ := a036349 n - a036349 (n - 1)

/-- The Bounded Prime Debt Conjecture for A395520. -/
theorem main : ∃ C : ℕ, ∀ p q k : ℕ, p.Prime → q.Prime → p < q → 1 ≤ k → a k = q →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + C ∧ a j = p := by
  sorry

end OMA.S_oeis_a395520
