import OMAReductions.R_oeis_a319012_R1

/-!
# Reduction oeis-a319012.R1.H2.R1: even vs odd tail indices

The parent says that `a n` is never a square for `n > 16`. That family splits
into even `n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a319012_R1_H2_R1

open OMA.S_oeis_a319012

/-- No even `n > 16` makes `a n` a square. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 16 < n → ¬ IsSquare (a n)

/-- No odd `n > 16` makes `a n` a square. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 16 < n → ¬ IsSquare (a n)

theorem main : H1 → H2 → OMA.R_oeis_a319012_R1.H2 := by
  intro heven hodd n hn
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn
  · exact hodd n h hn

end OMA.R_oeis_a319012_R1_H2_R1
