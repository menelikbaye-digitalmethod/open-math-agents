import OMAReductions.R_grid_prime_labeling_R1

-- Reduction grid-prime-labeling.R1.H2.R1 of step grid-prime-labeling.R1.H2
-- Credit: @johworks

/-! Split the open ordered rectangles at height three. The three-row case has
an unconditional proof by four matchings of arithmetic progressions. -/

namespace OMA.R_grid_prime_labeling_R1_H2_R1

open OMA.S_grid_prime_labeling

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ f : Fin 3 × Fin n ≃ Fin (3*n),
    ∀ p q, gridAdj 3 n p q → Nat.Coprime ((f p).val+1) ((f q).val+1)

def H2 : Prop :=
  ∀ m n : ℕ, 4 ≤ m → m ≤ n → ∃ f : Fin m × Fin n ≃ Fin (m*n),
    ∀ p q, gridAdj m n p q → Nat.Coprime ((f p).val+1) ((f q).val+1)

theorem main : H1 → H2 → OMA.R_grid_prime_labeling_R1.H2 := by
  intro three taller m n hm hn
  rcases eq_or_lt_of_le hm with eq|gt
  · subst m
    exact three n hn
  · exact taller m n gt hn

end OMA.R_grid_prime_labeling_R1_H2_R1
