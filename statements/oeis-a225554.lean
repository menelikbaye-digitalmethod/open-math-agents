import Mathlib

/-!
# A225554: King and empress against king

Source: https://oeis.org/A225554
OEIS conjecture by Vaclav Kotesovec. Formalization by retiredrats.
-/

namespace OMA.S_oeis_a225554

abbrev Square (n : ℕ) := Fin n × Fin n

structure Position (n : ℕ) where
  whiteKing : Square n
  blackKing : Square n
  empress : Option (Square n)

def distance (a b : ℕ) : ℕ := max a b - min a b

def between (a b c : ℕ) : Prop := min a c < b ∧ b < max a c

def kingStep {n : ℕ} (a b : Square n) : Prop :=
  a ≠ b ∧ distance a.1 b.1 ≤ 1 ∧ distance a.2 b.2 ≤ 1

/-- An empress can leap like a knight or slide like a rook. -/
def empressStep {n : ℕ} (a b : Square n) (occupied : Square n → Prop) : Prop :=
  (distance a.1 b.1 = 1 ∧ distance a.2 b.2 = 2) ∨
  (distance a.1 b.1 = 2 ∧ distance a.2 b.2 = 1) ∨
  (a.1 = b.1 ∧ a.2 ≠ b.2 ∧
    ∀ j : Fin n, between a.2 j b.2 → ¬ occupied (a.1, j)) ∨
  (a.2 = b.2 ∧ a.1 ≠ b.1 ∧
    ∀ i : Fin n, between a.1 i b.1 → ¬ occupied (i, a.2))

def Position.legal {n : ℕ} (p : Position n) : Prop :=
  p.whiteKing ≠ p.blackKing ∧ ¬ kingStep p.whiteKing p.blackKing ∧
    ∀ e, p.empress = some e → e ≠ p.whiteKing ∧ e ≠ p.blackKing

def Position.blackInCheck {n : ℕ} (p : Position n) : Prop :=
  ∃ e, p.empress = some e ∧ empressStep e p.blackKing (· = p.whiteKing)

def whiteMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.blackKing = p.blackKing ∧
    ((kingStep p.whiteKing q.whiteKing ∧ q.empress = p.empress) ∨
      (q.whiteKing = p.whiteKing ∧ ∃ e e', p.empress = some e ∧ q.empress = some e' ∧
        empressStep e e' (fun s => s = p.whiteKing ∨ s = p.blackKing)))

def blackMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.whiteKing = p.whiteKing ∧ kingStep p.blackKing q.blackKing ∧
    q.empress = (if p.empress = some q.blackKing then none else p.empress) ∧
    ¬ q.blackInCheck

def checkmate {n : ℕ} (p : Position n) : Prop :=
  p.blackInCheck ∧ ¬ ∃ q, blackMove p q

/-- Starting with White to move, White can force mate within the given number of
White moves. Requiring a Black reply in the recursive case excludes stalemate. -/
def whiteMatesWithin {n : ℕ} : ℕ → Position n → Prop
  | 0, _ => False
  | m + 1, p => ∃ q, whiteMove p q ∧
      (checkmate q ∨
        ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → whiteMatesWithin m r))

/-- The maximum of the minimum mate lengths from winning positions with White
on move, counting the mating move and using no move-count draw cutoff. -/
noncomputable def longestMate (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ p : Position n, p.legal ∧ p.empress.isSome = true ∧
    ¬ p.blackInCheck ∧ IsLeast {k : ℕ | whiteMatesWithin k p} m}

theorem main :
    Filter.Tendsto (fun n : ℕ => (longestMate n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (7 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a225554
