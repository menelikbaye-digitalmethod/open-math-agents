import OMAReductions.R_oeis_a367711_R1_H2_R2

/-!
# Reduction oeis-a367711.R1.H2.R2.H2.R1: bounded exceptions vs the tail

The parent classifies composite terms with `a n ≤ n` as the three proposed
exceptions `n = 9, 10, 59`. That family splits into the bounded range
`n < 60` (H1), which contains every listed exception, and the tail
`60 ≤ n` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a367711_R1_H2_R2_H2_R1

open OMA.S_oeis_a367711

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 60 → ¬ (a n).Prime → a n ≤ n →
    (n = 9 ∧ a n = 9) ∨ (n = 10 ∧ a n = 8) ∨ (n = 59 ∧ a n = 49)

def H2 : Prop :=
  ∀ n : ℕ, 60 ≤ n → ¬ (a n).Prime → a n ≤ n →
    (n = 9 ∧ a n = 9) ∨ (n = 10 ∧ a n = 8) ∨ (n = 59 ∧ a n = 49)

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2.H2 := by
  intro hfin htail n hn hp hle
  rcases lt_or_ge n 60 with h | h
  · exact hfin n hn h hp hle
  · exact htail n h hp hle

end OMA.R_oeis_a367711_R1_H2_R2_H2_R1
