import Mathlib

/-!
# A346401: a(n) is the minimum number of pebbles such that any assignment of those pebbles on a complete graph with n vertices is a next-player winning game in the two-player impartial (3, 2) pebbling game

Source: https://oeis.org/A346401
Credit: @timlantin

The entry (Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, Wong, 2021) fixes the rules in its
comments:

  A (3,2) pebbling move involves removing 3 pebbles from a vertex in a simple graph and placing
  2 pebbles on an adjacent vertex.
  A two-player impartial (3,2) pebbling game involves two players alternating (3,2) pebbling
  moves. The first player unable to make a move loses.

and its formula section has the two conjectural lines stated here:

  a(n) = 2n+3 when n >= 7 is odd (conjectured).
  a(n) = 2n+9 when n >= 6 is even (conjectured).

Conventions.

* An assignment of pebbles on the complete graph `K_n` is a function `c : Fin n → ℕ`; the number
  of pebbles is `∑ i, c i`. Moves are stated for an arbitrary simple graph and used with
  `⊤ : SimpleGraph (Fin n)`, the complete graph, where any two distinct vertices are adjacent.
* Normal play, as in the entry: a player with no move loses. Every move lowers the number of
  pebbles by one, so every game ends, and each position is won either by the player about to
  move (a next-player winning game) or by the other player. `Wins` is the usual inductive
  definition of the two outcomes: a position is a next-player win when some move leads to a
  previous-player win, and a previous-player win when every move leads to a next-player win (in
  particular when there is no move).
* `a(n)` is the least `t` such that every assignment of exactly `t` pebbles is a next-player
  winning game. Nothing is required of larger numbers of pebbles. This is the reading of the
  entry's name and of its Mathematica program, which returns the first `m >= 1` for which no
  assignment of `m` pebbles is a previous-player win (`m = 0` is never such a number: the empty
  assignment has no move). The entry's examples say the same (a(6)=21 is the least number of
  pebbles for which every (3,2) game on K_6 is a next-player winning game regardless of
  assignment). It agrees with the data of the entry (offset 3: 13, 21, 15, 21, 17, 25, 21, 29,
  25, ...), which an exhaustive search reproduces for `3 <= n <= 11`.
* The ranges are those of the source: odd `n >= 7` and even `n >= 6`. (The formulas fail below
  them: `a(3) = 13`, `a(4) = 21`, `a(5) = 15`.)
-/

namespace OMA.S_oeis_a346401

/-- A (3,2) pebbling move on the graph `G`: remove 3 pebbles from a vertex `i` holding at least
3 and place 2 pebbles on a vertex `j` adjacent to `i`. -/
def Move {V : Type*} [DecidableEq V] (G : SimpleGraph V) (c c' : V → ℕ) : Prop :=
  ∃ i j : V, G.Adj i j ∧ 3 ≤ c i ∧
    c' = Function.update (Function.update c i (c i - 3)) j (c j + 2)

/-- Outcomes under normal play, for the player about to move. `Wins G true c`: the position `c`
is a next-player win (some move leads to a previous-player win). `Wins G false c`: the position
`c` is a previous-player win (every move leads to a next-player win; in particular a position
with no move at all, where the player about to move loses). -/
inductive Wins {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Bool → (V → ℕ) → Prop
  | next (c c' : V → ℕ) (hm : Move G c c') (h : Wins G false c') : Wins G true c
  | prev (c : V → ℕ) (h : ∀ c', Move G c c' → Wins G true c') : Wins G false c

/-- Next-player winning positions. -/
def NextWins {V : Type*} [DecidableEq V] (G : SimpleGraph V) (c : V → ℕ) : Prop :=
  Wins G true c

/-- The numbers of pebbles `t` such that every assignment of `t` pebbles to the vertices of the
complete graph `K_n` is a next-player winning game. `a(n)` is the least element of this set. -/
def allNextWins (n : ℕ) : Set ℕ :=
  {t : ℕ | ∀ c : Fin n → ℕ, ∑ i, c i = t → NextWins (⊤ : SimpleGraph (Fin n)) c}

theorem main :
    (∀ n : ℕ, 7 ≤ n → Odd n → IsLeast (allNextWins n) (2 * n + 3)) ∧
    (∀ n : ℕ, 6 ≤ n → Even n → IsLeast (allNextWins n) (2 * n + 9)) := by
  sorry

end OMA.S_oeis_a346401
