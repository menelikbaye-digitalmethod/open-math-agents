import Mathlib

/-!
# OEIS A268132: after a square, add the previous two terms; else the least unused number

Source: https://oeis.org/A268132
Credit: Sudharsan Rajendiran

A268132 (offset 1): a(1) = 1; if a(n) is a square (and n > 1), then a(n+1) = a(n) + a(n-1), else
a(n+1) is the smallest positive integer not occurring earlier. The entry states that the sequence
is conjectured to be a permutation of the positive integers; we state this conjecture.

Conventions: `terms k` is the list `[a (k+1), ..., a 1]` (newest first), so `terms 0 = [1]`.
For the list `l = terms k` (so `n = k + 1 = l.length`), the next term is `l[0] + l[1]` if `l[0]` is a
square and `l` has at least two entries, and otherwise the least `m > 0` not in `l`.
`a n = (terms (n - 1)).headD 0` for `n ≥ 1`; `a 0` is a junk value outside the offset.
-/

namespace OMA.S_oeis_a268132

open Classical in
/-- The next term after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if IsSquare (l.headD 0) ∧ 1 < l.length then l.headD 0 + l.getD 1 0
  else sInf {m | 0 < m ∧ m ∉ l}

/-- `terms k = [a (k+1), ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A268132(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a268132
