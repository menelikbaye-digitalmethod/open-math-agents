import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1

/-!
# Reduction OeisA7918.conjecture2.R2.H2.R1.H1.R1: mid vs large real arguments

The parent is Dusart's explicit Chebyshev bound `|θ(x) - x| ≤ x / log³ x`
for all real `x ≥ 9·10^7`. That family splits into the mid-range
`9·10^7 ≤ x < 10^8` (H1) and the tail `10^8 ≤ x` (H2).
-/

-- Credit: @josephabickel

open Real Chebyshev

namespace OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℝ, 90000000 ≤ x → x < 100000000 →
    |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

def H2 : Prop :=
  ∀ x : ℝ, 100000000 ≤ x →
    |Chebyshev.theta x - x| ≤ x / Real.log x ^ 3

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R2_H2_R1.H1 := by
  intro hmid htail x hx
  rcases lt_or_ge x 100000000 with h | h
  · exact hmid x hx h
  · exact htail x h

end OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R1
