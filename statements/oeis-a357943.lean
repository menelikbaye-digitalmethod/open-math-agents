import Mathlib

/-!
# OEIS A357943: a(n) is the number of times the term a(n - 1 - a(n-1)) has appeared

Source: https://oeis.org/A357943
Credit: Sudharsan Rajendiran

A357943 (offset 0): `a(0) = 0`; `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the number of times
the term `a(n - 1 - a(n-1))` has appeared in the sequence (data: 0, 1, 2, 1, 1, 3, 1, 1, 5, ...).
The entry states that the sequence is conjectured to contain all positive numbers.

Conventions: as in the example of the entry (`a(5) = 3`: the value `a(3) = 1` has appeared three
times), the count is over the earlier terms `a(0), ..., a(n-1)`. `terms k` lists the first `k + 3`
terms `a(0), ..., a(k+2)`, newest first; for the list `l` of earlier terms, the new index is
`n = l.length`, and the term looked up is `a(n - 1 - a(n-1))` (one always has `a(n-1) ≤ n - 1`,
so the natural-number subtraction is exact).
-/

namespace OMA.S_oeis_a357943

/-- The term following the earlier terms `l` (listed newest first). -/
def next (l : List ℕ) : ℕ :=
  l.count (l.reverse.getD (l.length - 1 - l.getD 0 0) 0)

/-- The first `k + 3` terms of A357943, newest first. -/
def terms : ℕ → List ℕ
  | 0 => [2, 1, 0]
  | k + 1 => next (terms k) :: terms k

/-- A357943(n). -/
def a (n : ℕ) : ℕ := (terms n).reverse.getD n 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a357943
