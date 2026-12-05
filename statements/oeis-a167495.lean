import Mathlib

/-!
# OEIS A167495: records of the gcd-sequence differences are greater twin primes

Source: https://oeis.org/A167495
Credit: Sudharsan Rajendiran

A167495 lists the records in A167494, the list of first differences of A167493 that are different
from 1, where A167493 is: `a(1) = 2`; thereafter `a(n) = a(n-1) + gcd(n, a(n-1))` if `n` is odd,
and `a(n) = a(n-1) + gcd(n-2, a(n-1))` if `n` is even. Vladimir Shevelev conjectures that each
term `> 3` of A167495 is the greater member of a twin prime pair (A006512). We state: every record
value `r > 3` of the differences is prime with `r - 2` prime.

Conventions: `a 1 = 2` (`a 0` is a junk value); `d n = a(n+1) - a(n)` for `n >= 1`. The records of
A167494 are exactly the record values of `d` (a difference equal to 1 is never a record, as
`d 1 = 2`); `d n` is a record if `d m < d n` for all `1 <= m < n`.
-/

namespace OMA.S_oeis_a167495

/-- A167493(n) for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    if (n + 2) % 2 = 1 then a (n + 1) + Nat.gcd (n + 2) (a (n + 1))
    else a (n + 1) + Nat.gcd n (a (n + 1))

/-- The first differences `d n = a(n+1) - a(n)`. -/
def d (n : ℕ) : ℕ := a (n + 1) - a n

theorem main : ∀ n : ℕ, 1 ≤ n → (∀ m : ℕ, 1 ≤ m → m < n → d m < d n) → 3 < d n →
    (d n).Prime ∧ (d n - 2).Prime := by
  sorry

end OMA.S_oeis_a167495
