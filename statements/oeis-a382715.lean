import Mathlib

/-!
# OEIS A382715: Predecessor of n in A377091 (every integer appears in A377091)

Source: https://oeis.org/A382715
Credit: Sudharsan Rajendiran

A382715(n) is the term of A377091 that immediately precedes `n`, or `0` if `n` does not appear in
A377091. A377091 (offset 0): `a(0) = 0`; thereafter `a(n)` is the least integer (in absolute value)
not yet in the sequence such that the absolute difference `|a(n) - a(n-1)|` is a square, with ties
going to the positive value. It is a strong conjecture (N. J. A. Sloane et al., Conjecture 1 in
A377091) that every integer appears in A377091, so that `0` occurs in A382715 only for `n = 0`. We
state this conjecture: every integer `z` equals `a(n)` for some `n`.

Conventions: candidates are enumerated in the order `0, 1, -1, 2, -2, ...` (by absolute value, the
positive value first) via `dec : ℕ → ℤ`, and the next term is `dec` of the least index whose value
is unused and differs from the previous term by a perfect square (`IsSquare` of the `Int.natAbs` of
the difference). An admissible candidate always exists (unused values `x` with `x - a(n-1)` a large
square). `terms k` lists `a(0), ..., a(k)`, newest first.
-/

namespace OMA.S_oeis_a382715

/-- The candidate order `0, 1, -1, 2, -2, 3, -3, ...`. -/
def dec (m : ℕ) : ℤ :=
  if m = 0 then 0 else if m % 2 = 1 then ((m + 1) / 2 : ℕ) else -((m / 2 : ℕ) : ℤ)

/-- The term of A377091 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℤ) : ℤ :=
  dec (sInf {m : ℕ | dec m ∉ l ∧ IsSquare (Int.natAbs (dec m - l.headD 0))})

/-- `terms k = [a(k), ..., a(1), a(0)]` for A377091. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A377091(n). -/
noncomputable def a (n : ℕ) : ℤ := (terms n).headD 0

theorem main : ∀ z : ℤ, ∃ n : ℕ, a n = z := by
  sorry

end OMA.S_oeis_a382715
