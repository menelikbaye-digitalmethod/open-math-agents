import Mathlib

/-!
# A Hamiltonian path in the 15-puzzle graph

Source: https://mathoverflow.net/questions/472171
Credit: @sjortiz

This states the classical 4 × 4 puzzle question from Question 2. The vertices are
the configurations reachable from the solved board by legal slides.
-/

namespace OMA.S_mo_472171

abbrev Cell := Fin 4 × Fin 4

/-- A configuration maps each cell to the label of its occupant. Labels are
the occupants' cells on the solved board, including the blank at `(3, 3)`. -/
abbrev Configuration := Equiv.Perm Cell

def blank : Cell := (3, 3)

def neighboringCells (a b : Cell) : Prop :=
  Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val = 1

/-- A slide swaps the occupant of a neighboring cell with the blank. -/
def puzzleGraph : SimpleGraph Configuration :=
  SimpleGraph.fromRel fun before after =>
    let hole := before.symm blank
    ∃ cell, neighboringCells hole cell ∧
      after = (Equiv.swap hole cell).trans before

def solvableComponent : puzzleGraph.ConnectedComponent :=
  puzzleGraph.connectedComponentMk (Equiv.refl Cell)

open Classical in
theorem main :
    ∃ start finish : solvableComponent,
      ∃ path : solvableComponent.toSimpleGraph.Walk start finish, path.IsHamiltonian := by
  sorry

end OMA.S_mo_472171
