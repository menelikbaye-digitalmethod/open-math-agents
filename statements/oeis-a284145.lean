import Mathlib

/-!
# OEIS A284145: triangle of least unused integers coprime to their row, column and diagonals

Source: https://oeis.org/A284145
Credit: Sudharsan Rajendiran

A284145 is the triangle read by rows `T(n,k)`, `1 ≤ k ≤ n`, in which each term is the least positive
integer not yet appearing in the triangle that is coprime to all the terms in its associated row,
column, diagonal and antidiagonal. It begins `1; 2, 3; 5, 7, 4; 9, 11, 13, 17; ...`. The entry
states two conjectures:
1. the triangle is a permutation of the natural numbers;
2. with `F(k)` and `G(n)` the sets of prime factors of all terms in column `k` and in diagonal `n`
   (diagonal `n` originates at `T(n,1)`), each `F(k)` and `G(n)` is a permutation of the prime
   numbers (`F(1)` and `G(1)` also contain the term `1`).
We state both as a conjunction. Since the terms of one column (or one diagonal) are pairwise
coprime, each prime occurs in at most one of them; the content of conjecture 2 is that every prime
divides some term of column `k`, and some term of diagonal `n`, for all `k, n ≥ 1`.

Conventions: positions `(n, k)` are filled in reading order (row by row, left to right); `pos t` is
the position of the `t`-th entry (from `0`), and `a (t + 1) = val t` is the flattened sequence
(offset 1; `a 0 = 0` is a placeholder). Positions `(n, k)` and `(n', k')` are in the same row,
column, diagonal or antidiagonal when `n = n'`, `k = k'`, `n - k = n' - k'` or `n + k = n' + k'`
respectively; this reproduces the first 1035 terms (45 rows) of the b-file. Each new entry is the
least positive integer not used before and coprime to every earlier entry on one of its lines (such
integers always exist: a large prime). `st t` lists the first `t` entries, newest first, as
`(n, k, value)`. Conjecture 1 is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a284145

/-- The position after `(n, k)` in reading order. -/
def nextPos (p : ℕ × ℕ) : ℕ × ℕ := if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 1)

/-- The position of the `t`-th entry (from `0`); `pos 0 = (1, 1)`. -/
def pos : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | t + 1 => nextPos (pos t)

/-- `(n, k)` and `(n', k')` share a row, column, diagonal or antidiagonal. -/
def onLine (p q : ℕ × ℕ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + q.2 = q.1 + p.2 ∨ p.1 + p.2 = q.1 + q.2

/-- The entry placed at position `p` after the entries `l` (as `(n, k, value)`). -/
noncomputable def next (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (∀ e ∈ l, e.2.2 ≠ m) ∧
    ∀ e ∈ l, onLine (e.1, e.2.1) p → Nat.Coprime m e.2.2}

/-- The first `t` entries, newest first, as `(n, k, value)`. -/
noncomputable def st : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | t + 1 => ((pos t).1, (pos t).2, next (st t) (pos t)) :: st t

/-- The value of the `t`-th entry (from `0`), at position `pos t`. -/
noncomputable def val (t : ℕ) : ℕ := next (st t) (pos t)

/-- A284145(n) for `n ≥ 1`: the flattened triangle. -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else val (n - 1)

/-- Conjectures 1 and 2 of the entry. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    (∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).1 + 1 = (pos t).2 + d ∧ p ∣ val t) := by
  sorry

end OMA.S_oeis_a284145
