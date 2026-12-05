import Mathlib

/-!
# A minimal Sudoku with forty givens

Source: https://en.wikipedia.org/wiki/Mathematics_of_Sudoku#Maximum_number_of_givens
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the lower bound of forty on the maximum number of givens
of a minimal Sudoku. The exhibited grid has distinct clue positions
and exactly one valid completion. Removing any one clue leaves at
least two completions. The digits 0 through 8 represent 1 through 9.
-/

namespace OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle

abbrev Cell := Fin 81
abbrev Digit := Fin 9
abbrev Board := Cell → Digit
abbrev Clue := Cell × Digit

def peer (i j : Cell) : Bool :=
  (i != j) && (decide (i.val / 9 = j.val / 9) ||
    decide (i.val % 9 = j.val % 9) ||
    (decide (i.val / 27 = j.val / 27) && decide (i.val % 9 / 3 = j.val % 9 / 3)))

def valid (b : Board) : Prop :=
  ∀ i j : Cell, peer i j = true → b i ≠ b j

def agrees (givens : List Clue) (b : Board) : Prop :=
  ∀ c ∈ givens, b c.1 = c.2

def solves (givens : List Clue) (b : Board) : Prop :=
  valid b ∧ agrees givens b

theorem main :
    ∃ givens : List Clue, givens.length = 40 ∧ (givens.map Prod.fst).Nodup ∧
      (∃! b : Board, solves givens b) ∧
      ∀ c ∈ givens, ∃ x y : Board, x ≠ y ∧
        solves (givens.erase c) x ∧ solves (givens.erase c) y := by
  sorry

end OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle