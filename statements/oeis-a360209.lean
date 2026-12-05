import Mathlib

/-!
# OEIS A360209: sharing a factor with a(n-2) + a(n-1) but not with a(n-2)

Source: https://oeis.org/A360209
Credit: Sudharsan Rajendiran

A360209 is the lexicographically earliest infinite sequence of distinct positive numbers such that,
for `n > 2`, `a(n)` shares a factor with `a(n-2) + a(n-1)` but shares no factor with `a(n-2)`.
As explained in the entry, to keep the sequence infinite the chosen `a(n)` must also satisfy that
`a(n) + a(n-1)` has a prime factor not dividing `a(n-1)`; the terms are generated greedily with this
extra criterion (this reproduces the listed data). Scott R. Shannon (Jan 2023) conjectures that the
sequence is a permutation of the positive integers.

Conventions: `a(1) = 1`, `a(2) = 2`; `terms k` is the list `[a(k+2), ..., a(1)]` (newest first);
the next term after `[y, x, ...]` (so `y = a(n-1)`, `x = a(n-2)`) is the least `m ≥ 1` not yet used
with `1 < gcd(m, x + y)`, `gcd(m, x) = 1`, and some prime `p ∣ m + y` with `¬ p ∣ y`. The offset is 1:
`a n = (terms (n - 2)).headD 0` for `n ≥ 2`, and `a 1 = 1` (the value at `n = 0` is junk and is
excluded).
-/

namespace OMA.S_oeis_a360209

/-- The next term after the newest-first list `L = [a(n-1), a(n-2), ...]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 1 0 + L.getD 0 0) ∧
    Nat.gcd m (L.getD 1 0) = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m + L.getD 0 0 ∧ ¬ p ∣ L.getD 0 0}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A360209(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := if n ≤ 1 then 1 else (terms (n - 2)).headD 0

/-- The sequence is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a360209
