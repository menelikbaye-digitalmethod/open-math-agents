import Mathlib

/-!
# OEIS A208884: a(n) is the odd part of a(n-1) + n

Source: https://oeis.org/A208884
Credit: Sudharsan Rajendiran

A208884 (offset 1): `a(1) = 1` and, for `n > 1`, `a(n) = (a(n-1) + n)/2^k` where `2^k` is the largest
power of 2 dividing `a(n-1) + n`, i.e. `a(n)` is the odd part of `a(n-1) + n`. Ya-Ping Lu
conjectured (Jun 25 2020) that for any given odd number `m` there exists `nmax` such that all odd
numbers `≤ m` occur among `a(1), ..., a(nmax)`; equivalently, the sequence contains every odd
number. We state: every odd `m` equals `a n` for some `n ≥ 1`.

Conventions: the odd part of `x` is `x / 2 ^ padicValNat 2 x`; `a 0` is junk (set to `1`).
-/

namespace OMA.S_oeis_a208884

/-- The odd part of `x` (A000265). -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ padicValNat 2 x

/-- A208884(n) for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => oddPart (a (n + 1) + (n + 2))

theorem main : ∀ m : ℕ, Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a208884
