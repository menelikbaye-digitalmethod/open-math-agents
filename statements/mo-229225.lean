import Mathlib

/-!
# A losing L-shaped position in three-dimensional Chomp

Source: https://mathoverflow.net/questions/229225 (CC BY-SA 4.0)
Credit: @marcusbuffett

Question (MathOverflow 229225, 2016, question 3). Chomp is played on a board of cells
`(i, j, k)` of `2 × 3 × ℕ`. A move picks a remaining cell `(i, j, k)` and removes every cell
`(i', j', k')` with `i' ≥ i`, `j' ≥ j`, `k' ≥ k`; the player who takes `(0, 0, 0)` loses. The
position written as the matrix `[[a, b, c], [d, 0, 0]]` has `a` cells `(0, 0, k)`, `b` cells
`(0, 1, k)`, `c` cells `(0, 2, k)` and `d` cells `(1, 0, k)`, for `k` below the given height.
Is there a number `n` such that `[[n, n, n], [n, 0, 0]]` is a losing position?

`main` states that there is one, with `n > 0`.

Conventions:
* A board is given by its column heights `h i j` over the base `Fin 2 × Fin 3`; the cells are
  `(i, j, k)` with `k < h i j`. Every board reached from `[[n, n, n], [n, 0, 0]]` is closed
  downward, so this describes all positions that occur.
* Since taking `(0, 0, 0)` loses at once, nobody chooses it while another move exists, and the
  player facing the board with only `(0, 0, 0)` left loses. So the moves considered are the cells
  other than `(0, 0, 0)`, and a player with no such move loses.
* `Win h` (the player to move can force a win) and `Lose h` (every move leads to a `Win`
  position) are defined by the usual mutual induction.
-/

namespace OMA.S_mo_229225

/-- Column heights over the base `Fin 2 × Fin 3`. -/
abbrev Board := Fin 2 → Fin 3 → ℕ

/-- The board after taking cell `(i, j, k)`: every column `(i', j')` with `i ≤ i'` and `j ≤ j'`
is cut down to height at most `k`. -/
def move (h : Board) (i : Fin 2) (j : Fin 3) (k : ℕ) : Board :=
  fun i' j' => if i ≤ i' ∧ j ≤ j' then min (h i' j') k else h i' j'

mutual
  /-- The player to move has a move to a losing position. -/
  inductive Win : Board → Prop
    | intro {h : Board} (i : Fin 2) (j : Fin 3) (k : ℕ) :
        k < h i j → (i, j, k) ≠ (0, 0, 0) → Lose (move h i j k) → Win h
  /-- Every move of the player to move leads to a winning position for the opponent. -/
  inductive Lose : Board → Prop
    | intro {h : Board} :
        (∀ (i : Fin 2) (j : Fin 3) (k : ℕ), k < h i j → (i, j, k) ≠ (0, 0, 0) →
          Win (move h i j k)) → Lose h
end

/-- The position `[[a, b, c], [d, 0, 0]]`. -/
def lshape (a b c d : ℕ) : Board := ![![a, b, c], ![d, 0, 0]]

/-- Question 3: some `[[n, n, n], [n, 0, 0]]` with `n > 0` is a losing position. -/
theorem main : ∃ n : ℕ, 0 < n ∧ Lose (lshape n n n n) := by
  sorry

end OMA.S_mo_229225
