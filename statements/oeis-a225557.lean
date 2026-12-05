import Mathlib

/-!
# A225557: The longest king-and-two-bishops mate

Source: https://oeis.org/A225557
The winning side moves first and the mating move counts as one move.
-/

namespace OMA.S_oeis_a225557

abbrev Square (n : ℕ) := Fin n × Fin n

structure Position (n : ℕ) where
  whiteKing : Square n
  blackKing : Square n
  bishop : Fin 2 → Option (Square n)

def distance (a b : ℕ) : ℕ := max a b - min a b

def between (a b c : ℕ) : Prop := min a c < b ∧ b < max a c

def kingStep {n : ℕ} (p q : Square n) : Prop :=
  p ≠ q ∧ distance p.1 q.1 ≤ 1 ∧ distance p.2 q.2 ≤ 1

def bishopStep {n : ℕ} (p q : Square n) (occupied : Square n → Prop) : Prop :=
  p ≠ q ∧ distance p.1 q.1 = distance p.2 q.2 ∧
    ∀ r : Square n, between p.1 r.1 q.1 → between p.2 r.2 q.2 →
      distance p.1 r.1 = distance p.2 r.2 → ¬ occupied r

def Position.legal {n : ℕ} (p : Position n) : Prop :=
  p.whiteKing ≠ p.blackKing ∧ ¬ kingStep p.whiteKing p.blackKing ∧
    (∀ i b, p.bishop i = some b → b ≠ p.whiteKing ∧ b ≠ p.blackKing) ∧
    (∀ i j b, p.bishop i = some b → p.bishop j = some b → i = j)

def Position.blackInCheck {n : ℕ} (p : Position n) : Prop :=
  ∃ i b, p.bishop i = some b ∧
    bishopStep b p.blackKing (fun s => s = p.whiteKing ∨ ∃ j, p.bishop j = some s)

def whiteMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.blackKing = p.blackKing ∧
    ((kingStep p.whiteKing q.whiteKing ∧ q.bishop = p.bishop) ∨
      (q.whiteKing = p.whiteKing ∧ ∃ i b c,
        p.bishop i = some b ∧ q.bishop i = some c ∧
          (∀ j, j ≠ i → q.bishop j = p.bishop j) ∧
          bishopStep b c (fun s =>
            s = p.whiteKing ∨ s = p.blackKing ∨ ∃ j, p.bishop j = some s)))

def blackMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.whiteKing = p.whiteKing ∧ kingStep p.blackKing q.blackKing ∧
    (∀ i, q.bishop i = (if p.bishop i = some q.blackKing then none else p.bishop i)) ∧
    ¬ q.blackInCheck

def checkmate {n : ℕ} (p : Position n) : Prop :=
  p.blackInCheck ∧ ¬ ∃ q, blackMove p q

/-- White can force checkmate within the given number of White moves.
Requiring a legal Black reply before recursing excludes stalemate. -/
def matesWithin {n : ℕ} : ℕ → Position n → Prop
  | 0, _ => False
  | m + 1, p => ∃ q, whiteMove p q ∧
    (checkmate q ∨ ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → matesWithin m r))

def squareColor {n : ℕ} (p : Square n) : ℕ := (p.1.val + p.2.val) % 2

/-- The largest optimal mating length among winning initial positions with
White to move and both bishops on the board on opposite colors. -/
noncomputable def longestMate (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ p : Position n, p.legal ∧ ¬ p.blackInCheck ∧
    (∃ b c, p.bishop 0 = some b ∧ p.bishop 1 = some c ∧ squareColor b ≠ squareColor c) ∧
    IsLeast {k : ℕ | matesWithin k p} m}

theorem main :
    Filter.Tendsto (fun n : ℕ => (longestMate n : ℝ) / n)
      Filter.atTop (nhds (11 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a225557
