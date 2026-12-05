import Mathlib

/-!
# A225556: The longest king, bishop, and knight mate

Source: https://oeis.org/A225556
See also https://arxiv.org/abs/2405.04421, §4.
-/

namespace OMA.S_oeis_a225556

abbrev Square (n : ℕ) := Fin n × Fin n

structure Position (n : ℕ) where
  whiteKing : Square n
  blackKing : Square n
  bishop : Option (Square n)
  knight : Option (Square n)

def distance (a b : ℕ) : ℕ := max a b - min a b

def between (a b c : ℕ) : Prop := min a c < b ∧ b < max a c

def kingStep {n : ℕ} (p q : Square n) : Prop :=
  p ≠ q ∧ distance p.1 q.1 ≤ 1 ∧ distance p.2 q.2 ≤ 1

def knightStep {n : ℕ} (p q : Square n) : Prop :=
  (distance p.1 q.1 = 1 ∧ distance p.2 q.2 = 2) ∨
  (distance p.1 q.1 = 2 ∧ distance p.2 q.2 = 1)

def bishopStep {n : ℕ} (p q : Square n) (occupied : Square n → Prop) : Prop :=
  p ≠ q ∧ distance p.1 q.1 = distance p.2 q.2 ∧
    ∀ r : Square n, between p.1 r.1 q.1 → between p.2 r.2 q.2 →
      distance p.1 r.1 = distance p.2 r.2 → ¬ occupied r

def Position.legal {n : ℕ} (p : Position n) : Prop :=
  p.whiteKing ≠ p.blackKing ∧ ¬ kingStep p.whiteKing p.blackKing ∧
    (∀ b, p.bishop = some b → b ≠ p.whiteKing ∧ b ≠ p.blackKing ∧ p.knight ≠ some b) ∧
    (∀ s, p.knight = some s → s ≠ p.whiteKing ∧ s ≠ p.blackKing)

def Position.blackInCheck {n : ℕ} (p : Position n) : Prop :=
  (∃ b, p.bishop = some b ∧ bishopStep b p.blackKing (fun s =>
    s = p.whiteKing ∨ p.knight = some s)) ∨
  (∃ s, p.knight = some s ∧ knightStep s p.blackKing)

def whiteMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.blackKing = p.blackKing ∧
    ((kingStep p.whiteKing q.whiteKing ∧ q.bishop = p.bishop ∧ q.knight = p.knight) ∨
     (q.whiteKing = p.whiteKing ∧ q.knight = p.knight ∧ ∃ b c,
       p.bishop = some b ∧ q.bishop = some c ∧ bishopStep b c (fun s =>
         s = p.whiteKing ∨ s = p.blackKing ∨ p.knight = some s)) ∨
     (q.whiteKing = p.whiteKing ∧ q.bishop = p.bishop ∧ ∃ s t,
       p.knight = some s ∧ q.knight = some t ∧ knightStep s t))

def blackMove {n : ℕ} (p q : Position n) : Prop :=
  q.legal ∧ q.whiteKing = p.whiteKing ∧ kingStep p.blackKing q.blackKing ∧
    q.bishop = (if p.bishop = some q.blackKing then none else p.bishop) ∧
    q.knight = (if p.knight = some q.blackKing then none else p.knight) ∧
    ¬ q.blackInCheck

def checkmate {n : ℕ} (p : Position n) : Prop :=
  p.blackInCheck ∧ ¬ ∃ q, blackMove p q

def matesWithin {n : ℕ} : ℕ → Position n → Prop
  | 0, _ => False
  | m + 1, p => ∃ q, whiteMove p q ∧
    (checkmate q ∨ ((∃ r, blackMove q r) ∧ ∀ r, blackMove q r → matesWithin m r))

/-- Counts White's moves from legal winning positions with White to play.
The square a1 is dark. On odd boards the bishop begins on a dark square.
No move-count draw cutoff is included. -/
noncomputable def longestMate (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ p : Position n, p.legal ∧ ¬ p.blackInCheck ∧
    p.knight.isSome = true ∧
    (∃ b, p.bishop = some b ∧ (Odd n → Even (b.1.val + b.2.val))) ∧
    IsLeast {k : ℕ | matesWithin k p} m}

theorem main :
    Filter.Tendsto (fun n : ℕ => (longestMate n : ℝ) /
      ((n : ℝ) ^ 2 / 6 + (if Even n then 3 else 2) * (n : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_oeis_a225556
