import Mathlib

/-!
# OEIS A382623: positive integers containing an even digit d immediately preceded by a digit <= d

Source: https://oeis.org/A382623
Credit: Sudharsan Rajendiran

A382623 lists the positive integers that contain an even digit `d` immediately preceded by a digit
<= `d`. Its entry (Paolo Xausa, 2025) conjectures that these are exactly the numbers missing
from A382621, the lexicographically earliest sequence of distinct positive integers such that if a
digit `d` in the digit stream (ignoring commas) is even, the previous digit is > `d`
(A382621 begins 1, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11, 13, 15, 17, 19, 20, 30, 31, 32, 33, ...).

Conventions: decimal digits are taken most significant first (`ds`). A digit list is good when
every even digit at a position `i + 1` has its predecessor at position `i` > it; A382623
is the set of `m ≥ 1` whose own digit list is not good. A382621 is built greedily (following the
Python program in its entry): `terms k` lists its first `k + 1` terms, newest first, starting
from `a(1) = 1`, and `next l` is the least positive `m` not in `l` such that the digit stream
of the previous terms followed by the digits of `m` is good (such `m` exists, e.g. a large
repunit, whose digits are all odd). `a n` (offset 1) reads the `n`-th term. The statement:
for `m ≥ 1`, `m` is not a term of A382621 iff `m` is in A382623.
-/

namespace OMA.S_oeis_a382623

/-- The decimal digits of `k`, most significant first. -/
def ds (k : ℕ) : List ℕ := (Nat.digits 10 k).reverse

/-- Every even digit in `L` (after the first position) is preceded by a digit > it. -/
def Good (L : List ℕ) : Prop :=
  ∀ i : ℕ, i + 1 < L.length → Even (L.getD (i + 1) 0) → L.getD i 0 > L.getD (i + 1) 0

/-- The next term of A382621 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ Good (l.reverse.flatMap ds ++ ds m)}

/-- The first `k + 1` terms of A382621, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A382621(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- `m` is in A382623: some even digit of `m` is immediately preceded by a digit <= it. -/
def InB (m : ℕ) : Prop :=
  ∃ i : ℕ, i + 1 < (ds m).length ∧ Even ((ds m).getD (i + 1) 0) ∧
    (ds m).getD (i + 1) 0 ≥ (ds m).getD i 0

theorem main : ∀ m : ℕ, 1 ≤ m → ((¬ ∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔ InB m) := by
  sorry

end OMA.S_oeis_a382623
