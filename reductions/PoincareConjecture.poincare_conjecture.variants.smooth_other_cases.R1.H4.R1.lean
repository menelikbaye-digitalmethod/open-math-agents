import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1

open PoincareConjecture

def H1 : Prop :=
  ∀ n : ℕ, (n % 192 = 72 ∨ n % 192 = 144 ∨ n % 192 = 168) →
    ¬ SmoothConjectureFor.{0} n

def H2 : Prop :=
  ∀ n : ℕ, n > 200 → n % 2 = 0 →
    n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
    ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1.H4 := by
  intro hpublished hremaining n hn heven
  by_cases h : n % 192 = 72 ∨ n % 192 = 144 ∨ n % 192 = 168
  · exact hpublished n h
  · exact hremaining n hn heven (by tauto) (by tauto) (by tauto)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1