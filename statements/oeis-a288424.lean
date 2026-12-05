import Mathlib

/-!
# OEIS A288424: partial sums of A288384 (leading column of the A274650 triangle minus n)

Source: https://oeis.org/A288424
Credit: Sudharsan Rajendiran

A288424 is the sequence of partial sums of A288384, where A288384(n) is the `n`-th term of the
leading column of the triangle A274650 minus `n`. A274650 is the triangle `T(n,k)`, `0 <= k <= n`,
filled row by row from left to right starting with `T(0,0) = 0`, in which each term is the least
nonnegative integer such that no row, column, diagonal or antidiagonal contains a repeated term.
Hartmut F. W. Hoft conjectured (Jun 13 2017) that `a(n) >= 0` for all `n >= 0` and that `a(n)` is
unbounded. We state both as a conjunction.

Conventions: positions `(n, k)` are filled in reading order; `pos t` is the position of the `t`-th
entry (from `0`), so `pos (n(n+1)/2 + k) = (n, k)` for `k <= n`. Positions `(n, k)` and `(n', k')`
lie on a common row, column, diagonal or antidiagonal when `n = n'`, `k = k'`, `n - k = n' - k'` or
`n + k = n' + k'` respectively; this reproduces the first 120 terms of the A274650 b-file and all
105 listed terms of A288424 (and Hoft's values `a(346..351) = 0, 1, 2, 3, 4, 0`). `st t` lists the
first `t` entries, newest first, as `(n, k, value)`. The offset of A288384 and A288424 is 0, and
`a n = Sum_{i=0..n} (T(i,0) - i)` as an integer.
-/

namespace OMA.S_oeis_a288424

/-- The position after `(n, k)` in reading order. -/
def nextPos (p : ℕ × ℕ) : ℕ × ℕ := if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

/-- The position of the `t`-th entry (from `0`); `pos 0 = (0, 0)`. -/
def pos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => nextPos (pos t)

/-- `(n, k)` and `(n', k')` share a row, column, diagonal or antidiagonal. -/
def onLine (p q : ℕ × ℕ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + q.2 = q.1 + p.2 ∨ p.1 + p.2 = q.1 + q.2

/-- The entry placed at position `p` after the entries `l` (as `(n, k, value)`): the least
nonnegative integer not occurring on any line through `p`. -/
noncomputable def next (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  sInf {m : ℕ | ∀ e ∈ l, onLine (e.1, e.2.1) p → e.2.2 ≠ m}

/-- The first `t` entries, newest first, as `(n, k, value)`. -/
noncomputable def st : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | t + 1 => ((pos t).1, (pos t).2, next (st t) (pos t)) :: st t

/-- The value of the `t`-th entry (from `0`), at position `pos t`. -/
noncomputable def val (t : ℕ) : ℕ := next (st t) (pos t)

/-- A274650 `T(n, 0)`: the leading column of the triangle. -/
noncomputable def lead (n : ℕ) : ℕ := val (n * (n + 1) / 2)

/-- A288384(n) = `T(n, 0) - n`. -/
noncomputable def b (n : ℕ) : ℤ := (lead n : ℤ) - n

/-- A288424(n): partial sums of A288384. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), b i

theorem main : (∀ n : ℕ, 0 ≤ a n) ∧ ∀ M : ℤ, ∃ n : ℕ, M ≤ a n := by
  sorry

end OMA.S_oeis_a288424
