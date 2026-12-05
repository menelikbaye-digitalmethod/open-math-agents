import Mathlib

/-!
# OEIS A285004: records of cycle length for the divisor-count iteration s(k+1) = s(k) + (-1)^k d(s(k))

Source: https://oeis.org/A285004
Credit: Sudharsan Rajendiran

A285004 lists the numbers n that enter a cycle of greater length than that for any k < n in the
iteration sequence `s(0) = n`, `s(k+1) = s(k) + (-1)^k * d(s(k))`, where `d(n)` is the number of
divisors of `n` (A000005). The OEIS entry records that Claudia Spiro conjectured that for every
initial number `n` the iteration sequence is eventually periodic. We state Spiro's conjecture.

Conventions: `d m = (Nat.divisors m).card`, so `d 0 = 0`. Since `d m ≤ m`, the subtraction steps
never leave `ℕ`, so truncated subtraction agrees with integer subtraction. Even steps `k` add
`d(s(k))` and odd steps subtract it. Eventually periodic means: there are `N` and `p > 0` with
`s(k + p) = s(k)` for all `k ≥ N`. The initial number ranges over all positive integers.
-/

namespace OMA.S_oeis_a285004

/-- The number of divisors `d(m)` (A000005), with `d 0 = 0`. -/
def d (m : ℕ) : ℕ := (Nat.divisors m).card

/-- The iteration sequence started at `n`: `s n 0 = n`, `s n (k+1) = s n k + (-1)^k * d (s n k)`. -/
def s (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if k % 2 = 0 then s n k + d (s n k) else s n k - d (s n k)

/-- Spiro's conjecture: for every initial number `n ≥ 1` the iteration sequence is eventually
periodic. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k := by
  sorry

end OMA.S_oeis_a285004
