import OMAReductions.R_oeis_a367711_R1_H2_R2

/-!
# Reduction oeis-a367711.R1.H2.R2.H1.R1: initial terms vs sopfr tail

The parent is the conjunction of two independent claims: the first seven
terms strictly precede their indices, and from index 8 onward the sum of
prime factors of `a n` is strictly below the index. Those claims are H1
and H2.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1

open OMA.S_oeis_a367711

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 8 → n < a n

def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → sopfr (a n) < n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2.H1 := by
  intro hearly htail
  exact ⟨hearly, htail⟩

end OMA.R_oeis_a367711_R1_H2_R2_H1_R1
