import Mathlib

/-!
# OEIS A275418: numbers n such that n - 1 has exactly as many odd divisors as n + 1

Source: https://oeis.org/A275418
Credit: @Timochouk

Write `c(m)` for the number of odd divisors of `m` (OEIS A001227). A275418 lists the numbers
`n > 1` with `c(n - 1) = c(n + 1)`: `3, 4, 6, 11, 12, 13, 18, 21, 23, 25, 27, 30, …`. The
entry records three conjectures:

1. There are only finitely many `n` with `c(n - 1) = c(n + 1)` odd (`3, 99, 577, 3363, …`,
   see A276188).
2. There are only finitely many `n` with `c(n - 1) = c(n) = c(n + 1) = 2`
   (`6, 11, 12, 13, 23, 47, 192, 193, 383, 786432, …`).
3. There are only finitely many primes `p` with `c(p - 1) = c(p + 1)` prime
   (`11, 13, 23, 47, 193, 383, 577, …`).

`main` states all three, as a conjunction.

Conventions. `c m` counts the odd elements of `m.divisors`. As in the entry, `n` ranges over
the integers `n > 1`, so `n - 1 ≥ 1`. The third conjecture is about primes `p`, which are
`> 1` automatically. These definitions reproduce the listed terms of A275418 and of the three
lists above (checked by computer: below `90`, `4000`, `1000` and `1000` respectively).

This file only states the conjectures; it proves nothing.
-/

namespace OMA.S_oeis_a275418

/-- A001227(m): the number of odd divisors of `m`. -/
def c (m : ℕ) : ℕ := (m.divisors.filter Odd).card

/-- The three conjectures of A275418. -/
theorem main :
    {n : ℕ | 1 < n ∧ c (n - 1) = c (n + 1) ∧ Odd (c (n - 1))}.Finite ∧
    {n : ℕ | 1 < n ∧ c (n - 1) = 2 ∧ c n = 2 ∧ c (n + 1) = 2}.Finite ∧
    {p : ℕ | p.Prime ∧ c (p - 1) = c (p + 1) ∧ (c (p - 1)).Prime}.Finite := by
  sorry

end OMA.S_oeis_a275418
