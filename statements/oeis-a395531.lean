import Mathlib

/-!
# OEIS A395531: leftmost bricks of the rows of a greedy brick wall

Source: https://oeis.org/A395531
Credit: Sudharsan Rajendiran

Bricks of length 1, 2, 3, ... are laid in order on the top-right quadrant of the plane. Each brick
is placed as close to `x = 0` as possible, and on the highest row with bricks directly underneath
where the new brick does not overhang. A395531(n) is the length of the leftmost brick of row `n`
(offset 1), i.e. the brick that opens row `n`.
Aleksei Udovenko conjectured (May 2026): if `n = a(m)` for some `m ≥ 1`, then
`a(n) = n(n+3)/2 - m` (verified experimentally up to `m = 1172`, `n = 688491`).

Conventions (following the Python program of the entry): the wall is recorded as the list of
its row lengths, top row first. Brick `n` opens a new row on top (at `x = 0`) if the wall is empty
or `n` is at most the length of the current top row; otherwise it is appended to the right end of
the highest row `i` whose new length does not exceed the length of the row below it (the bottom
row always accepts it). `a m` is the first brick after which the wall has `m` rows, which is the
brick opening row `m`.
-/

namespace OMA.S_oeis_a395531

/-- Append a brick of length `n` to the highest admissible row of a wall given by its row
lengths, top row first: the first row (from the top) whose new length does not exceed the length
of the row below it, or else the bottom row. -/
def place (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x + n]
  | x :: y :: t => if x + n ≤ y then (x + n) :: y :: t else x :: place n (y :: t)

/-- The wall (row lengths, top row first) after brick `n` has been placed; `wall 0` is empty. -/
def wall : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    match wall n with
    | [] => [n + 1]
    | x :: t => if n + 1 ≤ x then (n + 1) :: x :: t else place (n + 1) (x :: t)

/-- A395531(m): the brick opening row `m`, i.e. the least `n` such that the wall after brick `n`
has exactly `m` rows. -/
noncomputable def a (m : ℕ) : ℕ := sInf {n : ℕ | (wall n).length = m}

theorem main :
    ∀ m ≥ 1, (a (a m) : ℚ) = (a m : ℚ) * (a m + 3) / 2 - m := by
  sorry

end OMA.S_oeis_a395531
