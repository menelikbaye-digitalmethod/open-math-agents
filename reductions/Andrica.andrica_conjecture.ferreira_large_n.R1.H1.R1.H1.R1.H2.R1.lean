import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

/-!
# Reduction Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1.H2.R1:
even vs odd Oppermann lower intervals

The parent asks for a prime in the interval `(m(m+1), (m+1)^2)` for every
sufficiently large `m`. That family splits into the even indices (H1) and
the odd indices (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H2_R1

/-- A prime in `(m(m+1), (m+1)^2)` for every sufficiently large even `m`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Even m → ∃ p : ℕ, m * (m + 1) < p ∧ p < (m + 1) ^ 2 ∧ p.Prime

/-- A prime in `(m(m+1), (m+1)^2)` for every sufficiently large odd `m`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m → ∃ p : ℕ, m * (m + 1) < p ∧ p < (m + 1) ^ 2 ∧ p.Prime

theorem main : H1 → H2 →
    OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H2 := by
  intro heven hodd
  obtain ⟨Ne, he⟩ := heven
  obtain ⟨No, ho⟩ := hodd
  refine ⟨max Ne No, fun m hm => ?_⟩
  rcases Nat.even_or_odd m with h | h
  · exact he m (le_trans (le_max_left _ _) hm) h
  · exact ho m (le_trans (le_max_right Ne No) hm) h

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1_H2_R1
