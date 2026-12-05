import OMAReductions.R_Green75_green_75_R1
import Mathlib

-- Reduction Green75.green_75.R1.H2.R1 of step Green75.green_75.R1.H2
-- Credit: @james-lodge

namespace OMA.R_Green75_green_75_R1_H2_R1
open Green75 Finset Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (∀ p ∈ X, ∀ q ∈ X, p ≠ q → #{x ∈ X | cross p q x = 0} ≤ 101) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), 2 ≤ #X →
    (∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ 102 ≤ #{x ∈ X | cross p q x = 0}) →
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ imbalance X p q ≤ 100

theorem main : H1 → H2 → OMA.R_Green75_green_75_R1.H2 := by
  intro h1 h2 X hX _
  by_cases h : ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ 102 ≤ #{x ∈ X | cross p q x = 0}
  · exact h2 X hX h
  · apply h1 X hX
    intro p hp q hq hpq
    by_contra hgt
    exact h ⟨p, hp, q, hq, hpq, by omega⟩

end OMA.R_Green75_green_75_R1_H2_R1
