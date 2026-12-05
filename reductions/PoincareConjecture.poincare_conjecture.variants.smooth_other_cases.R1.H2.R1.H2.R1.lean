import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1
import Mathlib

-- Reduction of PoincareConjecture...smooth_other_cases.R1.H2.R1.H2
-- Credit: @vantawhiteout
-- Splits the finite range 140 <= n <= 200 at 170.

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1

open PoincareConjecture

def H1 : Prop := ∀ n : ℕ, 140 ≤ n → n ≤ 170 → n % 2 = 0 →
  n ≠ 176 → ¬ SmoothConjectureFor.{0} n

def H2 : Prop := ∀ n : ℕ, 170 < n → n ≤ 200 → n % 2 = 0 →
  n ≠ 176 → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1.H2 := by
  intro h1 h2 n h140 h200 hmod h176
  by_cases h : n ≤ 170
  · exact h1 n h140 h hmod h176
  · exact h2 n (by omega) h200 hmod h176

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1
