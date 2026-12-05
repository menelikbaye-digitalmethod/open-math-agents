import Mathlib

/-!
# OEIS A308632: largest aggressor for the maximum number of peaceable coexisting queens

Source: https://oeis.org/A308632
Credit: Sudharsan Rajendiran

A250000(n) is the maximum number `m` such that `m` white queens and `m` black queens can coexist on an
`n X n` chessboard without any queen attacking a queen of the opposite color. A308632(n) is the largest
number `k` of queens of one color that can coexist with `m = A250000(n)` queens of the other color
(offset 1; data 0, 0, 2, 3, 4, 6, 7, 10, 12, 15, 19). Dmitry Kamenetsky conjectured (Oct 14 2019) that
`a(n) - A250000(n) ≤ 2` for all `n`.

Conventions: squares are `Fin n × Fin n`; two squares are on a common line (row, column, diagonal or
antidiagonal) when they agree in the first coordinate, the second coordinate, the difference or the sum
of coordinates (this includes equal squares, so the two colors occupy disjoint squares). Blocking
pieces are irrelevant: if a white and a black queen share a line, then some white and black queens are
adjacent along that line and attack each other. Queens of the same color never conflict. For `n ≤ 2`,
A250000(n) = 0 and the entry lists a(n) = 0; we adopt this convention by setting `a n = 0` whenever
A250000(n) = 0 (otherwise `k` would be unbounded by the count of free squares). All suprema are of
bounded sets of naturals (at most `n^2`). Checked by brute force against the data for `n ≤ 6`.
-/

namespace OMA.S_oeis_a308632

/-- Squares `p` and `q` share a row, column, diagonal or antidiagonal (or are equal). -/
def OnLine {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ ((p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2) ∨ ((p.1 : ℤ) + p.2 = (q.1 : ℤ) + q.2)

/-- `w` white and `b` black queens can coexist peaceably on the `n X n` board. -/
def Coexist (n w b : ℕ) : Prop :=
  ∃ W B : Finset (Fin n × Fin n), W.card = w ∧ B.card = b ∧ ∀ p ∈ W, ∀ q ∈ B, ¬ OnLine p q

/-- A250000(n): the maximum `m` such that `m` white and `m` black queens coexist peaceably. -/
noncomputable def A250000 (n : ℕ) : ℕ := sSup {m : ℕ | Coexist n m m}

/-- A308632(n): the largest `k` such that `k` queens coexist with `A250000(n)` queens of the other
color (set to 0 when A250000(n) = 0, as in the entry's data). -/
noncomputable def a (n : ℕ) : ℕ :=
  if A250000 n = 0 then 0 else sSup {k : ℕ | Coexist n (A250000 n) k}

/-- Kamenetsky's conjecture: `a(n) - A250000(n) ≤ 2` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ A250000 n + 2 := by
  sorry

end OMA.S_oeis_a308632
