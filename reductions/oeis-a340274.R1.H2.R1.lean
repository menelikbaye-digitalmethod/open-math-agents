import OMAReductions.R_oeis_a340274_R1

namespace OMA.R_oeis_a340274_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → p % 8 = 3 → 3 < p →
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧
    IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → p % 8 = 7 → 3 < p →
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧
    IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a340274_R1.H2 := by
  intro h3 h7 p hp h4 hgt
  by_cases hmod : p % 8 = 3
  · exact h3 p hp h4 hmod hgt
  · have hmod7 : p % 8 = 7 := by omega
    exact h7 p hp h4 hmod7 hgt

end OMA.R_oeis_a340274_R1_H2_R1
