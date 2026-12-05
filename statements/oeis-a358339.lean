import Mathlib

/-!
# A358339: nonequivalent KRvK positions of a given DTM on an n × n board.

Source: https://oeis.org/A358339
Credit: @journeyseeker29-dotcom

A(n,k) (n >= 3, k >= 0) counts D4-orbits of positions in the king-and-rook versus king
endgame on an n × n chessboard whose distance to mate, measured in ply, is k. Colours
cannot be swapped, because only one side has a rook. Positions that are stalemate, or
from which the lone king can immediately capture the rook, are draws and are not counted;
A(n,0) counts checkmates.

Move generation follows the conventions of the already-stated companion A225552, extended
to both sides to move and to a ply (half-move) clock. A position is legal when the three
pieces occupy distinct squares of the board, the kings are not adjacent, and the side that
is not to move is not in check (for the rook side to move, this means the lone king is not
in check). Distance to mate is the least number of ply in which the rook side can force
checkmate: the rook side minimises, the lone king maximises and may not capture the rook
on a mating line. Equivalence is the action of the eight symmetries of the square.

Conjecture 1: if A(n+1,k) is nonzero, then it is strictly greater than A(n,k).
(The entry also records several further conjectures on eventual polynomials in n and on
coefficient asymptotics, some of which assume Conjecture 2; those are left unstated here.)
-/

namespace OMA.S_oeis_a358339

/-- A KRvK position: white king, white rook, black king, and whether White (the rook side)
is to move. -/
structure Pos where
  wk : ℤ × ℤ
  wr : ℤ × ℤ
  bk : ℤ × ℤ
  wtm : Bool

/-- The square `s` lies on the `n × n` board. -/
def OnBoard (n : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < n ∧ 0 ≤ s.2 ∧ s.2 < n

/-- King adjacency: distinct squares at Chebyshev distance at most `1`. -/
def KAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ |a.1 - b.1| ≤ 1 ∧ |a.2 - b.2| ≤ 1

/-- The line directions of the rook. -/
def dirs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- A sliding move (or attack) along a line from `q` to `s`, where no square strictly
between them satisfies the blocking predicate `blk`. -/
def Slide (blk : ℤ × ℤ → Prop) (q s : ℤ × ℤ) : Prop :=
  ∃ d ∈ dirs, ∃ k : ℕ, 1 ≤ k ∧ s = (q.1 + k * d.1, q.2 + k * d.2) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ blk (q.1 + j * d.1, q.2 + j * d.2)

/-- The rook on `q` attacks the square `b` when the only other piece on the board is the
white king on `wk` (the black king does not shield squares behind itself). -/
def Attacked (wk q b : ℤ × ℤ) : Prop :=
  Slide (fun s => s = wk) q b

/-- A legal Black king move from `bk` to `b`; `b = wr` is a capture of the rook. -/
def BMove (n : ℕ) (wk wr bk b : ℤ × ℤ) : Prop :=
  OnBoard n b ∧ KAdj bk b ∧ b ≠ wk ∧ ¬ KAdj b wk ∧ (b = wr ∨ ¬ Attacked wk wr b)

/-- A legal White move: a king move or a rook move (the rook may not capture the king). -/
def WMove (n : ℕ) (wk wr bk wk' wr' : ℤ × ℤ) : Prop :=
  (wr' = wr ∧ OnBoard n wk' ∧ KAdj wk wk' ∧ wk' ≠ wr ∧ wk' ≠ bk ∧ ¬ KAdj wk' bk) ∨
  (wk' = wk ∧ OnBoard n wr' ∧ wr' ≠ wk ∧ wr' ≠ bk ∧
    Slide (fun s => s = wk ∨ s = bk) wr wr')

/-- A legal position: distinct on-board pieces, kings not adjacent, and the side that is
not to move is not in check. -/
def Legal (n : ℕ) (p : Pos) : Prop :=
  OnBoard n p.wk ∧ OnBoard n p.wr ∧ OnBoard n p.bk ∧
    p.wk ≠ p.wr ∧ p.wr ≠ p.bk ∧ p.wk ≠ p.bk ∧ ¬ KAdj p.wk p.bk ∧
    (p.wtm → ¬ Attacked p.wk p.wr p.bk)

/-- White can force checkmate in at most `k` ply from `p`. -/
def MateIn (n : ℕ) : ℕ → Pos → Prop
  | 0, p =>
    ¬ p.wtm ∧ Attacked p.wk p.wr p.bk ∧ ¬ ∃ b, BMove n p.wk p.wr p.bk b
  | k + 1, p =>
    if p.wtm then
      ∃ wk' wr', WMove n p.wk p.wr p.bk wk' wr' ∧
        MateIn n k ⟨wk', wr', p.bk, false⟩
    else
      (∃ b, BMove n p.wk p.wr p.bk b ∧ b ≠ p.wr) ∧
        ∀ b, BMove n p.wk p.wr p.bk b →
          b ≠ p.wr ∧ MateIn n k ⟨p.wk, p.wr, b, true⟩

/-- The eight symmetries of the square, acting on board coordinates. -/
def d4Apply (n : ℕ) (i : Fin 8) (s : ℤ × ℤ) : ℤ × ℤ :=
  let x := s.1
  let y := s.2
  let m : ℤ := (n : ℤ) - 1
  match i.val with
  | 0 => (x, y)
  | 1 => (m - x, y)
  | 2 => (x, m - y)
  | 3 => (m - x, m - y)
  | 4 => (y, x)
  | 5 => (m - y, x)
  | 6 => (y, m - x)
  | 7 => (m - y, m - x)
  | _ => (x, y)

/-- Apply a square symmetry to a position (the side to move is unchanged). -/
def mapPos (n : ℕ) (i : Fin 8) (p : Pos) : Pos :=
  ⟨d4Apply n i p.wk, d4Apply n i p.wr, d4Apply n i p.bk, p.wtm⟩

/-- Equivalence of positions under the action of D4. -/
def EquivPos (n : ℕ) (p q : Pos) : Prop :=
  ∃ i : Fin 8, mapPos n i p = q

/-- The D4-orbit of a position. -/
def orbit (n : ℕ) (p : Pos) : Set Pos :=
  {q | EquivPos n p q}

/-- A legal position whose distance to mate is exactly `k` ply. -/
def HasDTM (n k : ℕ) (p : Pos) : Prop :=
  Legal n p ∧ IsLeast {j | MateIn n j p} k

/-- A(n,k): the number of nonequivalent positions with DTM `k`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  {o : Set Pos | ∃ p, HasDTM n k p ∧ o = orbit n p}.ncard

/-- Conjecture 1: a nonzero count A(n+1,k) is always strictly larger than A(n,k). -/
theorem main :
    ∀ n k : ℕ, 3 ≤ n → A (n + 1) k ≠ 0 → A n k < A (n + 1) k := by
  sorry

end OMA.S_oeis_a358339
