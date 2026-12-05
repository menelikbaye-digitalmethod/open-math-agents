import OMAReductions.R_oeis_a235112_R1_H2_R1

/-!
# Reduction oeis-a235112.R1.H2.R1.H2.R1: even vs odd finite arguments

The parent is the Rosser–Schoenfeld upper bound on `p_n` over the finite
range `6 ≤ n < 6·10^6`. That family splits into even `n` (H1) and odd `n`
(H2).
-/

-- Credit: @josephabickel

open Real Nat

namespace OMA.R_oeis_a235112_R1_H2_R1_H2_R1

open OMA.S_oeis_a235112

def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n → n < 6000000 →
    (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n))

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 6 ≤ n → n < 6000000 →
    (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n))

theorem main : H1 → H2 → OMA.R_oeis_a235112_R1_H2_R1.H2 := by
  intro heven hodd n hn6 hn
  rcases Nat.even_or_odd n with h | h
  · exact heven n h hn6 hn
  · exact hodd n h hn6 hn

end OMA.R_oeis_a235112_R1_H2_R1_H2_R1
