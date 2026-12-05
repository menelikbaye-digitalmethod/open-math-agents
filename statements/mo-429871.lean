import Mathlib

/-!
# In the Game of Life, at most two live cells die out in one step

Title of the post: 'Robust (=error-correcting) configurations in Conway's Game of Life'.

Source: https://mathoverflow.net/questions/429871

The posing sentence, quoted from the post (TeX as posted):

'Clearly, at least $2$ -robust configurations exist, since the all-dead one is such (any configuration with
$\leq 2$ living cells evolves to the all-dead one).'

Reading choices.
* The board is the plane ℤ × ℤ, the post's second setting ('the game of life on $\mathbb{Z}^2$'). On a torus with
  both sides at least 3 the neighbourhood of every cell is the same as in the plane; on smaller tori the eight
  neighbours of a cell are not distinct and the rule needs conventions the post does not give.
* A configuration with at most 2 living cells is a finite set C of cells with C.card ≤ 2. The neighbours of x are
  the 8 cells y ≠ x with |y.1 - x.1| ≤ 1 and |y.2 - x.2| ≤ 1, and one step of Conway's rule (B3/S23) makes x alive
  exactly when x is alive with 2 or 3 live neighbours, or dead with exactly 3 (`IsAliveNext C x`).
* 'evolves to the all-dead one' is stated as: after one step no cell is alive. (The all-dead configuration stays
  dead, which is the case C = ∅ of the same statement.)
* The post's questions (whether k-robust configurations exist for larger k, and how to build them) are not
  formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_429871

/-- The number of live neighbours of the cell `x` in the configuration `C`. -/
def liveNeighbours (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : ℕ :=
  (C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1)).card

/-- Conway's rule B3/S23: the cell `x` is alive after one step of the configuration `C`. -/
def IsAliveNext (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : Prop :=
  (x ∈ C ∧ (liveNeighbours C x = 2 ∨ liveNeighbours C x = 3)) ∨ (x ∉ C ∧ liveNeighbours C x = 3)

theorem main : ∀ C : Finset (ℤ × ℤ), C.card ≤ 2 → ∀ x : ℤ × ℤ, ¬ IsAliveNext C x := by
  sorry

end OMA.S_mo_429871
