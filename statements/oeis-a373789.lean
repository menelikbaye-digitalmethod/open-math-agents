import Mathlib

/-!
# OEIS A373789: indices of record high points in A372072

Source: https://oeis.org/A373789
Credit: Sudharsan Rajendiran

A373390 is defined by `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the smallest unused positive
number that is coprime to `a(n-1)` but has a common factor with at least one of `a(1), ..., a(n-2)`.
A372072(m) is the index where `m` appears in A373390 (or `-1` if `m` never appears; it is proved in
A373390 that every positive integer appears). A373789 lists the indices of record high points of
A372072, i.e. the `m ≥ 1` with `A372072(j) < A372072(m)` for all `1 ≤ j < m`. The entry conjectures
that this sequence consists of 1, 4, 6, 10 and the primes.

Conventions: `terms n = [a(1), ..., a(n)]` is built greedily; `a 0` is a junk value. `w m` is the
least index `i ≥ 1` with `a i = m`, or `-1` if none exists (in `ℤ`). The conjecture is stated as: for
`m ≥ 1`, `m` is a record index iff `m ∈ {1, 4, 6, 10}` or `m` is prime. These definitions reproduce
the listed data of A373390 and A373789.
-/

namespace OMA.S_oeis_a373789

/-- The next term after `L = [a(1), ..., a(k)]`: `k + 1` if `k < 3`, otherwise the least unused
positive `m` coprime to the last entry and sharing a factor with an entry before the last one. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if L.length < 3 then L.length + 1 else
    sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getLastD 0) ∧
      ∃ j, j + 1 < L.length ∧ 1 < Nat.gcd m (L.getD j 0)}

/-- `terms n = [a(1), ..., a(n)]` for A373390. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (terms n)]

/-- A373390(n) for `n ≥ 1` (offset 1; the value at `0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

open Classical in
/-- A372072(m): the index where `m` appears in A373390, or `-1` if it never appears. -/
noncomputable def w (m : ℕ) : ℤ :=
  if h : ∃ i, 1 ≤ i ∧ a i = m then ((Nat.find h : ℕ) : ℤ) else -1

theorem main : ∀ m : ℕ, 1 ≤ m →
    ((∀ j : ℕ, 1 ≤ j → j < m → w j < w m) ↔
      (m = 1 ∨ m = 4 ∨ m = 6 ∨ m = 10 ∨ m.Prime)) := by
  sorry

end OMA.S_oeis_a373789
