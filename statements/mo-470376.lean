import Mathlib

/-!
# Hex: is there a single-stone edge template on every row?

Source: https://mathoverflow.net/questions/470376 (CC BY-SA), question 3
Credit: @journeyseeker29-dotcom

The post asks several questions about a single stone on an infinite Hex board. Question 3 is:
"For arbitrarily large N, does N-th edge template exists? N-th edge template is the minimum area to
connect one stone to the edge at a distance of N-1." It cites HexWiki (Category: Edge templates) and the
known minimal widths f(2)=2, f(3)=4, f(4)=7, f(5)=10, f(6)=14, f(7)=17; templates are known up to the
7th row. HexWiki's page "Open problems about edge templates" asks the same thing: "is there a
single-stone 8th row edge template? Is there a single-stone 1000th row edge template?" No 8th row
template is known. This file states the positive answer: every row has one.

Definitions (HexWiki, "Template"): a template guarantees a connection; its carrier is the set of its
cells, and the connection must hold even when the opponent moves first and may occupy any empty carrier
cell. A template is minimal by definition, but carriers are finite, so a minimal one exists as soon as
any finite carrier works. We therefore state the existence of a finite carrier.

Conventions.
* Cells are `(row, col) : ℤ × ℤ` in axial coordinates on the half-board `row ≥ 1`; row 1 touches
  Black's edge. The six neighbours of `(r, c)` are `(r, c ± 1)`, `(r + 1, c)`, `(r - 1, c)`,
  `(r + 1, c - 1)`, `(r - 1, c + 1)`; so a row-2 cell touches the two row-1 cells `(1, c)`, `(1, c + 1)`.
* The stone is Black's, at `(N, 0)` (by translation, the column does not matter). It is "connected to
  the edge" when a chain of adjacent black cells joins it to a cell of row 1 (a row-1 stone is
  connected).
* The carrier `S` is a duplicate-free list of empty cells (not the stone, all in rows `≥ 1`; HexWiki
  allows carrier cells in rows above the stone, so no upper bound is imposed). White moves first; the
  players alternate, each claiming an empty cell of `S`, until `S` is full or the stone is connected.
  Moves outside the carrier are irrelevant: a White move outside only gives Black a free move, so the
  game confined to `S` with White first is exactly the template condition.
* `blackWins` is the plain minimax of this finite game (fuel = number of empty cells).

Checks (`#eval`, and an independent Python solver): the empty carrier works for `N = 1`; for `N = 2`
the two row-1 cells below the stone work and one alone does not; for `N = 3` the minimal carriers have
8 empty cells and are exactly the ziggurat and its mirror image (exhaustive search), width 4 = f(3);
for `N = 4` no carrier inside a row-1 span of 6 cells works, while the 21-cell carrier spanning 7
row-1 cells (columns -1..5) does, reproducing f(4) = 7.
-/

namespace OMA.S_mo_470376

/-- A cell `(row, col)`. -/
abbrev Cell := ℤ × ℤ

/-- Hex adjacency in axial coordinates. -/
def adj (a b : Cell) : Bool :=
  (b.1 - a.1, b.2 - a.2) ∈ ([(0, 1), (0, -1), (1, 0), (-1, 0), (1, -1), (-1, 1)] : List (ℤ × ℤ))

/-- One growth step of the black chain `reached` inside the black cells `black`. -/
def grow (black reached : List Cell) : List Cell :=
  reached ++ black.filter (fun x => !reached.contains x && reached.any (adj x))

/-- The stone `s` is joined to row 1 through the cells `black`. -/
def connected (black : List Cell) (s : Cell) : Bool :=
  ((grow black)^[black.length + 1] [s]).any (fun x => x.1 = 1)

/-- Black, owning `black` and the stone `s`, wins the game on the empty cells `empty`
(`whiteToMove`: White moves next). Black wins when the stone gets connected to the edge. -/
def blackWins (s : Cell) : ℕ → List Cell → List Cell → Bool → Bool
  | 0, _, black, _ => connected black s
  | n + 1, empty, black, whiteToMove =>
    if connected black s then true
    else if empty = [] then false
    else if whiteToMove then empty.all (fun c => blackWins s n (empty.erase c) black false)
    else empty.any (fun c => blackWins s n (empty.erase c) (c :: black) true)

/-- `S` is the carrier of an edge template for a single black stone on row `N`. -/
def IsEdgeTemplate (N : ℕ) (S : List Cell) : Prop :=
  S.Nodup ∧ (∀ c ∈ S, 1 ≤ c.1) ∧ ((N : ℤ), 0) ∉ S ∧
    blackWins ((N : ℤ), 0) S.length S [] true = true

/-- MathOverflow 470376, question 3: for every row `N ≥ 1` there is a single-stone edge template. -/
theorem main : ∀ N : ℕ, 1 ≤ N → ∃ S : List Cell, IsEdgeTemplate N S := by
  sorry

end OMA.S_mo_470376
