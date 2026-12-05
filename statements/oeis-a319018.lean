import Mathlib

/-!
# The eight new cells in OEIS A319018 at generations of the form 2^k + 1

Bradley Klee's conjecture describes where the knight-move cellular automaton adds
cells one generation after a power of two. The initial cell is at the origin.

Source: https://oeis.org/A319018 (Bradley Klee, December 16, 2018).
Credit: @Cameron-Lyons
-/

namespace OMA.S_oeis_a319018

abbrev Cell := ℤ × ℤ

/-- Two lattice cells are a knight's move apart. -/
def knightNeighbors (a b : Cell) : Prop :=
  let dx := (a.1 - b.1).natAbs
  let dy := (a.2 - b.2).natAbs
  (dx = 1 ∧ dy = 2) ∨ (dx = 2 ∧ dy = 1)

/-- Generation 1 consists of the origin. Subsequent updates use the previous generation. -/
def onCells : ℕ → Set Cell
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 =>
    let previous := onCells (n + 1)
    previous ∪ {a | ∃! b : Cell, b ∈ previous ∧ knightNeighbors a b}

/-- The newly activated cells lie exactly at the intersections of the four lines and circle. -/
theorem main : ∀ k : ℕ,
    onCells (2 ^ k + 1) \ onCells (2 ^ k) =
      {p : Cell |
        (p.2 = 2 * p.1 ∨ p.2 = -2 * p.1 ∨ p.1 = 2 * p.2 ∨ p.1 = -2 * p.2) ∧
        p.1 ^ 2 + p.2 ^ 2 = 5 * 4 ^ k} := by
  sorry

end OMA.S_oeis_a319018
