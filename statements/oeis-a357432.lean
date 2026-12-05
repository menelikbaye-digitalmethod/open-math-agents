import Mathlib

/-!
# OEIS A357432: sum of all terms appears in the concatenation of the previous terms

Source: https://oeis.org/A357432
Credit: Sudharsan Rajendiran

A357432: `a(1) = 1`; `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not occurring
earlier such that `a(n)` plus the sum of all previous terms appears in the string concatenation of
`a(1)..a(n-1)` (in decimal). The OEIS entry states the conjecture that the sequence is a permutation
of the positive integers; we state it as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first); `terms 0 = [2, 1]`.
The concatenation of `a(1)..a(n-1)` is the list of their decimal digits, most significant first, in
order of the terms; the number `x` appears in it when its decimal digit list (most significant
first, no leading zeros) is a contiguous sublist (`List.IsInfix`). `next l` is the least `m ≥ 1`,
not in `l`, with that property for `x = (sum of l) + m`, taken as `sInf` of the set of such `m`
(the conjecture includes that this set is always nonempty).
`a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a357432

/-- Decimal digits of `x`, most significant first. -/
def decStr (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The string concatenation of the terms `l` (given newest first), as a digit list. -/
def concatStr (l : List ℕ) : List ℕ := l.reverse.flatMap decStr

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ decStr (l.sum + m) <:+: concatStr l}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A357432(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a357432
