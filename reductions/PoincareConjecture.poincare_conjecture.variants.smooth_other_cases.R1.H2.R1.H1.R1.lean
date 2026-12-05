import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1
import Mathlib

-- Reduction of PoincareConjecture...smooth_other_cases.R1.H2.R1.H1
-- Credit: @vantawhiteout
-- Splits the finite range 4 < n < 140 at 100.

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R1

open PoincareConjecture

def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 100 → n % 2 = 0 →
  n ≠ 6 → n ≠ 12 → n ≠ 56 → ¬ SmoothConjectureFor.{0} n

def H2 : Prop := ∀ n : ℕ, 100 < n → n < 140 → n % 2 = 0 →
  n ≠ 6 → n ≠ 12 → n ≠ 56 → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1.H1 := by
  intro h1 h2 n hn4 hn140 hmod h6 h12 h56
  by_cases h : n ≤ 100
  · exact h1 n hn4 h hmod h6 h12 h56
  · exact h2 n (by omega) hn140 hmod h6 h12 h56

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R1
