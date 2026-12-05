import Mathlib

/-!
# OEIS A357433: binary string of a(n) plus the running sum appears in the binary concatenation

Source: https://oeis.org/A357433
Credit: Sudharsan Rajendiran

A357433: `a(1) = 1`; `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not occurring
earlier such that the binary string of `a(n)` plus the sum of all previous terms appears in the
binary string concatenation of `a(1)..a(n-1)`. The sequence is conjectured to be a permutation of
the positive integers (Scott R. Shannon, Sep 2022); this is what we state. (The fixed points found
in the first 20000 terms are an observation, not part of the statement.)

Conventions: the binary string of `x` is `bin x = (Nat.digits 2 x).reverse`, most significant bit
first and without leading zeros. Reading the name as in the data, the string tested is
`bin (a(n) + a(1) + ... + a(n-1))`, and appearing means being a contiguous substring
(`List.IsInfix`) of `bin a(1) ++ ... ++ bin a(n-1)`. `terms k = [a(k+2), ..., a(1)]` (newest
first) and `next l` is the least positive `m` not in `l` with this property (as an `sInf`).
The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` (offset 1; `a 0` is a junk value).
-/

namespace OMA.S_oeis_a357433

/-- The binary string of `x`, most significant bit first. -/
def bin (x : ℕ) : List ℕ := (Nat.digits 2 x).reverse

/-- The next term given the previous terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ List.IsInfix (bin (m + l.sum)) (l.reverse.map bin).flatten}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A357433(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a357433
