import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1

/-!
# Reduction OeisA7918.conjecture2.R2.H2.R1.H2.R1: even vs odd finite arguments

The parent is the Rosser–Schoenfeld lower bound `n / log n ≤ π(n)` on the
finite range `17 ≤ n < 9·10^7`. That family splits into even `n` (H1) and
odd `n` (H2).
-/

-- Credit: @josephabickel

open Real Nat

namespace OMA.R_OeisA7918_conjecture2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Even n → 17 ≤ n → n < 90000000 →
    (n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 17 ≤ n → n < 90000000 →
    (n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R2_H2_R1.H2 := by
  intro heven hodd n hn17 hn90
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn17 hn90
  · exact hodd n h hn17 hn90

end OMA.R_OeisA7918_conjecture2_R2_H2_R1_H2_R1
