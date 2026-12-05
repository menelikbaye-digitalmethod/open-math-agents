import Mathlib

/-!
# Winning strategies for five- and six-in-a-row on the infinite board

Source: https://mathoverflow.net/questions/471302
Credit: @sjortiz

We use the square grid ℤ × ℤ, with any line containing the required number
of consecutive stones counting as a win. An opening consists of disjoint
finite stone sets, neither already winning, and a player to move. The
six-in-a-row conjecture starts from the empty board with Black first.
-/

namespace OMA.S_mo_471302

abbrev Cell := ℤ × ℤ

/-- False represents Black and true represents White. -/
abbrev Opening := Bool → Finset Cell

/-- A winning segment can be horizontal, vertical, or diagonal. -/
def HasLine (length : ℕ) (stones : Set Cell) : Prop :=
  ∃ (start : Cell) (dx dy : ℤ),
    ((dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1)) ∧
      ∀ j : Fin length,
        (start.1 + (j.val : ℤ) * dx, start.2 + (j.val : ℤ) * dy) ∈ stones

def turn (first : Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then first else !first

def vacantInOpening (opening : Opening) (cell : Cell) : Prop :=
  ∀ player : Bool, cell ∉ opening player

def stonesAfter (opening : Opening) (first : Bool) (moves : ℕ → Cell)
    (n : ℕ) (player : Bool) : Set Cell :=
  (opening player : Set Cell) ∪
    {cell | ∃ i < n, turn first i = player ∧ moves i = cell}

/-- A legal strategy forces a winning line before the opponent does. -/
def CanForceWin (length : ℕ) (opening : Opening) (first player : Bool) : Prop :=
  ∃ strategy : List Cell → Cell,
    (∀ history : List Cell, history.Nodup →
      (∀ cell ∈ history, vacantInOpening opening cell) →
      turn first history.length = player →
      vacantInOpening opening (strategy history) ∧ strategy history ∉ history) ∧
    ∀ moves : ℕ → Cell, Function.Injective moves →
      (∀ i, vacantInOpening opening (moves i)) →
      (∀ i, turn first i = player →
        moves i = strategy (List.ofFn fun j : Fin i => moves j.val)) →
      ∃ n : ℕ, HasLine length (stonesAfter opening first moves n player) ∧
        ∀ m < n, ¬ HasLine length (stonesAfter opening first moves m (!player))

theorem main :
    (∀ (opening : Opening) (first : Bool),
      Disjoint (opening false) (opening true) →
      (∀ player : Bool, ¬ HasLine 5 (opening player : Set Cell)) →
      ∃ player : Bool, CanForceWin 5 opening first player) ∧
    (∀ player : Bool, ¬ CanForceWin 6 (fun _ => ∅) false player) := by
  sorry

end OMA.S_mo_471302
