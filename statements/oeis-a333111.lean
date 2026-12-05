import Mathlib

/-!
# OEIS A333111: least unused term making n+1 coprime to the partial sum

Source: https://oeis.org/A333111
Credit: Sudharsan Rajendiran

A333111(n) (offset 1) is the least positive integer not used earlier such that `n + 1` and the sum
of the terms `a(1) + ... + a(n)` are coprime. The sequence begins 1, 3, 5, 2, 6, 7, 9, 4, 10, ...
The OEIS entry states the conjecture that it is a permutation of the positive integers.

Conventions: `terms k` is the list `[a(k), ..., a(1)]` (newest first), with `terms 0 = []`;
`next N l` is the least positive integer not in `l` with `N` coprime to `l.sum + m`. Such an `m`
always exists (e.g. any `m` larger than all of `l` with `l.sum + m` a prime larger than `N`), so the
`sInf` is the intended least element. `a n := (terms n).headD 0`, so `a 0 = 0` is junk and the
sequence proper is `a 1, a 2, ...`. The permutation conjecture is stated as `Set.BijOn a` from the
positive integers onto the positive integers.
-/

namespace OMA.S_oeis_a333111

/-- The least positive integer `m` not in `l` such that `N` and `l.sum + m` are coprime. -/
noncomputable def next (N : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime N (l.sum + m)}

/-- `terms k = [a(k), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => next (k + 2) (terms k) :: terms k

/-- A333111(n) for `n ≥ 1` (the value at `0` is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a333111
