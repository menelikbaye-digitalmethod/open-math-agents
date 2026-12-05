import Mathlib

/-!
# The Snake and the Hunter

Source: https://mathoverflow.net/questions/244949 (CC BY-SA)
Credit: @journeyseeker29-dotcom

The game is played on the `6 × 6` grid of points. The snake moves first and joins two adjacent
points (horizontally or vertically adjacent, not diagonally) by a line. From then on the players
alternate (hunter, snake, hunter, …), each lengthening the snake by one line at either of its two
ends, without the snake "biting" itself, i.e. without revisiting a point. The round ends when
neither end can be extended; the result is the number of lines of the snake. The snake tries to
make it as long as possible, the hunter as short as possible. The question asks for the length
obtained when both players play optimally.

Reading choices:
* A snake is the list of its points in order; its length (number of lines) is the list length
  minus one. Extending at an end means prepending or appending a point adjacent to that end and
  not already on the snake.
* `value k s snakeToMove` is the optimal final length from snake `s`, with `k` an upper bound on
  the number of points still unvisited (so the recursion is structural). When no extension is
  possible the round ends.
* `gameValue R C` maximises over the snake's opening line. The question names the `6 × 6` grid
  ("say `6 × 6`") and asks for that length; `main` states its value.
* The value is computed by exhaustive minimax search (a C++ program, independently re-run with a
  packed table); on smaller grids the same search gives
  `2×2: 3, 2×3: 5, 3×3: 8, 3×4: 11, 4×4: 15, 4×5: 19, 5×5: 21, 5×6: 27`, and `6×6: 31`
  (181,379,000 positions), and `#eval` of the
  definitions below reproduces the small cases.
-/

namespace OMA.S_mo_244949

/-- Two grid points are joined by a line: horizontally or vertically adjacent. -/
def Adj {R C : ℕ} (p q : Fin R × Fin C) : Bool :=
  (p.1 = q.1 && (p.2.val + 1 = q.2.val || q.2.val + 1 = p.2.val)) ||
  (p.2 = q.2 && (p.1.val + 1 = q.1.val || q.1.val + 1 = p.1.val))

/-- The grid points, row by row. -/
def points (R C : ℕ) : List (Fin R × Fin C) :=
  (List.finRange R).flatMap fun i => (List.finRange C).map fun j => (i, j)

/-- All snakes obtained from `s` by one legal lengthening at either end. -/
def extensions {R C : ℕ} (s : List (Fin R × Fin C)) : List (List (Fin R × Fin C)) :=
  match s.head?, s.getLast? with
  | some h, some t =>
      ((points R C).filter (fun v => Adj h v && !(s.contains v))).map
          (fun v => v :: s) ++
      ((points R C).filter (fun v => Adj t v && !(s.contains v))).map
          (fun v => s ++ [v])
  | _, _ => []

/-- Optimal final length (number of lines) from snake `s`; `snakeToMove` says whose turn it is. -/
def value {R C : ℕ} : ℕ → List (Fin R × Fin C) → Bool → ℕ
  | 0, s, _ => s.length - 1
  | k + 1, s, snakeToMove =>
      match extensions s with
      | [] => s.length - 1
      | e :: es =>
          if snakeToMove then
            es.foldl (fun acc s' => max acc (value k s' false)) (value k e false)
          else
            es.foldl (fun acc s' => min acc (value k s' true)) (value k e true)

/-- The value of the round on the `R × C` grid: the snake picks the opening line, then the hunter
moves. -/
def gameValue (R C : ℕ) : ℕ :=
  (((points R C).flatMap fun p => (points R C).map fun q => (p, q)).filter
      (fun e => Adj e.1 e.2)).foldl
    (fun acc e => max acc (value (R * C) [e.1, e.2] false)) 0

/-- MathOverflow 244949: with optimal play on the `6 × 6` grid the snake has length `31`. -/
theorem main : gameValue 6 6 = 31 := by
  sorry

end OMA.S_mo_244949
