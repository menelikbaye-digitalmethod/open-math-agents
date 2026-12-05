import Mathlib

/-!
# A190646: Least number k such that d(k-1) = d(k+1) = 2n or 0 if no such k exists, where
d(n)=A000005(n).

Source: https://oeis.org/A190646
Credit: @Squee451

Data (offset 1): 4, 7, 19, 41, 127252, 199, 26890624, 919, 17299, 6641, 25269208984376, 3401, ...

Conjecture (Chai Wah Wu, Mar 13 2019, in the entry's comments): if p is an odd prime, then a(p) is
even.

Conventions.
* `d n` is the number of divisors of `n` (`Nat.divisors`, with `d 0 = 0`).
* "a(p) is even" is stated for the least `k ≥ 1` with `d(k-1) = d(k+1) = 2p` whenever such a `k`
  exists; when none exists a(p) = 0, which is even, so nothing is asserted in that case.
* The statement is the conjecture exactly as written, for every odd prime `p`, including `p = 3`.

Note. As written the conjecture fails at p = 3: the entry's own data give a(3) = 19, which is odd
(d(18) = d(20) = 6 and no smaller k works). The terms a(5), a(7), a(11), a(13), ... listed in the
entry are even, so the intended claim may have been for primes p >= 5; that is a different
statement, not formalized here.
-/

namespace OMA.S_oeis_a190646

/-- The number of divisors of `n`. -/
def d (n : ℕ) : ℕ := n.divisors.card

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ,
    IsLeast {k : ℕ | 1 ≤ k ∧ d (k - 1) = 2 * p ∧ d (k + 1) = 2 * p} k → Even k := by
  sorry

end OMA.S_oeis_a190646
