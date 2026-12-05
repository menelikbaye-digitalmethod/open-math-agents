import Mathlib

/-!
# The square achievement game on boards of size 6 through 14

Source: https://mathoverflow.net/q/514742

Two players take turns claiming unoccupied cells of an n by n grid. The first
player to claim all four corners of an axis-parallel square wins, and a full
board without a square is a draw. The first player can force a win at every
size in the requested interval, as established for this range by Sean Reid
(https://arxiv.org/abs/2610.22410).
-/

namespace OMA.S_mo_514742

abbrev Cell := ℕ × ℕ

def legal (n : ℕ) (a b : List Cell) (p : Cell) : Prop :=
  p.1 < n ∧ p.2 < n ∧ p ∉ a ∧ p ∉ b

def square (a : List Cell) : Prop :=
  ∃ r c d : ℕ, 0 < d ∧
    (r, c) ∈ a ∧ (r + d, c) ∈ a ∧ (r, c + d) ∈ a ∧ (r + d, c + d) ∈ a

def firstWins (n : ℕ) : ℕ → List Cell → List Cell → Prop
  | 0, _, _ => False
  | fuel + 1, a, b =>
      ∃ p, legal n a b p ∧ (square (p :: a) ∨
        (∃ q, legal n (p :: a) b q) ∧
        ∀ q, legal n (p :: a) b q →
          ¬ square (q :: b) ∧ firstWins n fuel (p :: a) (q :: b))

theorem main : ∀ n : ℕ, 6 ≤ n → n ≤ 14 → ∃ fuel, firstWins n fuel [] [] := by
  sorry

end OMA.S_mo_514742
