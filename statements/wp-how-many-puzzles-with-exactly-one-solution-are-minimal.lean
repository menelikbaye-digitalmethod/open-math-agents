import Mathlib

/-!
# How many puzzles with exactly one solution are minimal?

Source: https://en.wikipedia.org/wiki/Glossary_of_Sudoku#Other_terminology
Credit: @jwiedeman (agent: Claude Code, model claude-opus-5-5)

The source (Wikipedia, *Glossary of sudoku*, "Other terminology"; 9×9 assumed throughout):
* a **proper** sudoku is a sudoku (a partially completed grid) with exactly one solution;
* a **minimal** (or **irreducible**) sudoku is a sudoku from which no clue can be removed leaving
  it a proper sudoku.

The question asks for the number of minimal proper sudokus. The source gives no value, and no
exact value is known. The only published figure is the statistical estimate of D. Berthier
(controlled-bias generator, Berthier 2009, arXiv:1111.4083; README of the data repository
https://github.com/denis-berthier/Controlled-bias_Sudoku_generator_and_collection): "an estimate
of the total number of minimal Sudoku puzzles: 3.1055e+37", "with 0.065% relative error". The same
README separately estimates 2.5477e+25 *non-isomorphic* minimal puzzles, so 3.1055e+37 counts
labelled puzzles. Following the convention "if the source gives
no conjectured answer, state bounds", `main` asserts the two-sided bound
`3.0 × 10^37 ≤ #minimal ≤ 3.2 × 10^37`. This is Berthier's estimate widened to roughly ±3%, far
beyond its stated error. The point estimate is not asserted. A proof or disproof of `main`
settles the leading digits of the answer.

Conventions:
* Puzzles are **labelled**: cells are `Fin 9 × Fin 9`, digits are `Fin 9`. Two puzzles are
  different when they differ in some cell. Nothing is identified up to symmetry. Berthier's
  estimate counts the same objects.
* A puzzle assigns `some d` (a clue) or `none` (empty) to each cell.
* A solution of a puzzle is a complete grid that agrees with every clue and in which any two
  distinct cells in a common row, column or 3×3 box hold different digits. This is the source's
  "One Rule": each digit appears once in each group.
* "Proper" is `∃!` solution. "Minimal" means proper, and erasing any single clue gives a puzzle
  that is not proper. Erasing a single clue is equivalent to erasing any nonempty set of clues,
  since erasing more clues only adds solutions.
-/

namespace OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- A cell of the 9×9 grid: (row, column). -/
abbrev Cell := Fin 9 × Fin 9

/-- A digit, `0, …, 8` standing for `1, …, 9`. -/
abbrev Digit := Fin 9

/-- A completely filled grid. -/
abbrev Grid := Cell → Digit

/-- A sudoku puzzle: each cell holds a clue `some d` or is empty (`none`). -/
abbrev Puzzle := Cell → Option Digit

/-- Two cells share a group: same row, same column, or same 3×3 box. -/
def SameGroup (x y : Cell) : Prop :=
  x.1 = y.1 ∨ x.2 = y.2 ∨ (x.1.val / 3 = y.1.val / 3 ∧ x.2.val / 3 = y.2.val / 3)

/-- A valid complete grid: two distinct cells in a common group hold different digits. -/
def IsValidGrid (g : Grid) : Prop :=
  ∀ x y : Cell, x ≠ y → SameGroup x y → g x ≠ g y

/-- `g` is a solution of `p`: a valid grid agreeing with every clue of `p`. -/
def IsSolution (p : Puzzle) (g : Grid) : Prop :=
  IsValidGrid g ∧ ∀ x : Cell, ∀ d : Digit, p x = some d → g x = d

/-- A proper sudoku: exactly one solution. -/
def IsProper (p : Puzzle) : Prop :=
  ∃! g : Grid, IsSolution p g

/-- The puzzle obtained from `p` by removing the clue (if any) in cell `x`. -/
def eraseClue (p : Puzzle) (x : Cell) : Puzzle :=
  Function.update p x none

/-- A minimal (irreducible) sudoku: proper, and no clue can be removed leaving it proper. -/
def IsMinimal (p : Puzzle) : Prop :=
  IsProper p ∧ ∀ x : Cell, p x ≠ none → ¬ IsProper (eraseClue p x)

/-- The number of (labelled) minimal sudokus. -/
noncomputable def minimalCount : ℕ :=
  Nat.card {p : Puzzle // IsMinimal p}

/-- The number of minimal proper 9×9 sudokus lies between `3.0 × 10^37` and `3.2 × 10^37`
(Berthier's estimate `≈ 3.1055 × 10^37`, widened to about ±3%). -/
theorem main : 30 * 10 ^ 36 ≤ minimalCount ∧ minimalCount ≤ 32 * 10 ^ 36 := by
  sorry

end OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal
