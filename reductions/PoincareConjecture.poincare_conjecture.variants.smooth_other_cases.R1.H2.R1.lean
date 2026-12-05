import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1

open PoincareConjecture

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n < 140 → n % 2 = 0 →
    n ≠ 6 → n ≠ 12 → n ≠ 56 → ¬ SmoothConjectureFor.{0} n

def H2 : Prop :=
  ∀ n : ℕ, 140 ≤ n → n ≤ 200 → n % 2 = 0 → n ≠ 176 →
    ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1.H2 := by
  intro hlow hhigh n hn hexcluded heven hbound h176
  by_cases h : n < 140
  · apply hlow n hn h heven
    all_goals
      intro heq
      subst n
      exact hexcluded (by simp [SmoothTrueValues])
  · exact hhigh n (Nat.le_of_not_gt h) hbound heven h176

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1