import OMAReductions.R_oeis_a366274_R1_H2_R1

/-!
# Reduction oeis-a366274.R1.H2.R1.H2.R1: even vs odd finite arguments

The parent is the Rosser–Schoenfeld upper bound on `π(x)` over the finite
range `599 ≤ x < 178482302`. That family splits into even `x` (H1) and
odd `x` (H2).
-/

-- Credit: @josephabickel

open Real Nat

namespace OMA.R_oeis_a366274_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, Even x → 599 ≤ x → x < 178482302 →
    (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x))

def H2 : Prop :=
  ∀ x : ℕ, Odd x → 599 ≤ x → x < 178482302 →
    (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x))

theorem main : H1 → H2 → OMA.R_oeis_a366274_R1_H2_R1.H2 := by
  intro heven hodd x hx599 hx
  rcases Nat.even_or_odd x with h | h
  · exact heven x h hx599 hx
  · exact hodd x h hx599 hx

end OMA.R_oeis_a366274_R1_H2_R1_H2_R1
