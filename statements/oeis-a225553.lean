import Mathlib

/-!
# OEIS A225553: Longest checkmate in king and amazon versus king endgame on an n X n chessboard

Source: https://oeis.org/A225553
Credit: Sudharsan Rajendiran

A225553(n) (offset 3) is the length (number of White moves) of the longest forced checkmate in the
endgame king and amazon versus king on an `n × n` chessboard, White to move. The entry conjectures that `a(n) = floor((n+2)/2)` for `n > 10`.

Conventions (standard chess rules restricted to this material): squares are integer pairs
`(x, y)` with `0 ≤ x, y < n`. A position is given by the white king `wk`, the white amazon `q` and the
black king `bk`, with White to move. A starting position is legal when the three squares are on the
board and distinct, the kings are not adjacent, and Black is not in check. White moves either the king
(one step, not onto an occupied square, not adjacent to the black king) or the amazon (an amazon moves like a queen, any distance along a rank, file or diagonal without jumping over a king, or like a knight, jumping; it may not
capture a king). Black then moves the king one step onto a square not adjacent to the white king and
not attacked by the amazon (with the black king removed from the board, so the amazon attacks through
its old square); Black may capture the amazon if it is not adjacent to the white king, which ends the game
as a draw. Black is checkmated when in check with no legal move; Black having no legal move while not in
check is stalemate (a draw). `Win n k wk q bk` says White can force checkmate within `k` White moves;
the length of a won position is the least such `k`, and `a n` is the supremum of these lengths over
all legal starting positions (a bounded set, since there are finitely many positions; it is `0` when
no position is won, as in the OEIS value for the smallest boards). We checked by retrograde analysis
that this definition reproduces the OEIS terms for `3 ≤ n ≤ 8`.
-/

namespace OMA.S_oeis_a225553

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most `1`. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The line directions of the amazon. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- A sliding move (or attack) along a line from `q` to `s`, where no square strictly between them
satisfies the blocking predicate `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- A knight jump from `q` to `s`. -/
def Jump (q s : ℤ × ℤ) : Prop :=
  (|s.1 - q.1| = 1 ∧ |s.2 - q.2| = 2) ∨ (|s.1 - q.1| = 2 ∧ |s.2 - q.2| = 1)

/-- The amazon on `q` reaches (moves to or attacks) `s`, with squares satisfying `blk` blocking lines. -/
def Reach (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  Slide blk q s ∨ Jump q s

/-- The amazon on `q` attacks the square `b` when the only other piece on the board is the white king
on `wk` (the black king is ignored, so it does not shield squares behind itself). -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Reach (fun s => s = wk) q b

/-- A legal Black king move from `bk` to `b` in the position `(wk, q, bk)`, Black to move;
`b = q` is a capture of the amazon. -/
def BMove (n : ℕ) (wk q bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = q ∨ ¬ Attacked wk q b)

/-- A legal White move from `(wk, q, bk)` to `(wk', q', bk)`: a king move or a amazon move. -/
def WMove (n : ℕ) (wk q bk wk' q' : ℤ × ℤ) : Prop :=
  (q' = q ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ q ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n q' ∧ q' ≠ wk ∧ q' ≠ bk ∧ Reach (fun s => s = wk ∨ s = bk) q q')

/-- `Win n k wk q bk`: with White to move in `(wk, q, bk)`, White can force checkmate within `k`
moves. After the White move Black is not stalemated (in check or has a move); every Black reply
must avoid capturing the amazon and lead to a forced win in `k - 1`; checkmate is the case of no reply. -/
def Win (n : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Prop
  | 0, _, _, _ => False
  | k + 1, wk, q, bk => ∃ wk' q', WMove n wk q bk wk' q' ∧
      (Attacked wk' q' bk ∨ ∃ b, BMove n wk' q' bk b) ∧
      ∀ b, BMove n wk' q' bk b → b ≠ q' ∧ Win n k wk' q' b

/-- A legal starting position with White to move. -/
def Start (n : ℕ) (wk q bk : ℤ × ℤ) : Prop :=
  OnBoard n wk ∧ OnBoard n q ∧ OnBoard n bk ∧ wk ≠ q ∧ q ≠ bk ∧ wk ≠ bk ∧
    ¬ KAdj wk bk ∧ ¬ Attacked wk q bk

/-- A225553(n): the longest forced checkmate (in White moves) over all legal starting positions. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}

theorem main : ∀ n : ℕ, 10 < n → a n = (n + 2) / 2 := by
  sorry

end OMA.S_oeis_a225553
