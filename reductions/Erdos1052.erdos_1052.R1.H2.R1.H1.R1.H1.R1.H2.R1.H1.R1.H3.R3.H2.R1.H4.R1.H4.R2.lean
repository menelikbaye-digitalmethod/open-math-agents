import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1

-- Reduction 2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4
-- Credit: @vantawhiteout
-- Splits the two shapes of a: the linear branch a = 8p and the square branch a = 8p^2.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ (a p : ℕ) (R : Finset ℕ), p.Prime → 53 ≤ p →
    a = 8 * p →
    (∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → r = 257 ∨ 32 * p ∣ r - 1) →
    a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 27 * (47 + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (a + 1) * (3 ^ 5 * 257 * 37 * 31 * 47) * (∏ r ∈ R, r) →
    (∀ r ∈ R, ¬ 5 ∣ r + 1 ∧ ¬ 19 ∣ r + 1 ∧ ¬ 257 ∣ r + 1) →
    (∑ r ∈ R, (r + 1).factorization 3) + (47 + 1 : ℕ).factorization 3 = 5 → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (a p : ℕ) (R : Finset ℕ), p.Prime → 53 ≤ p →
    (a = 8 * p ^ 2 ∧ 1024 ≤ p ∧ p % 3 = 2 ∧ (8 * p + 1).Prime ∧
      2 ^ (8 * p + 1) - 1 ∈ R ∧ (2 ^ (8 * p + 1) - 1).Prime) →
    (∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → r = 257 ∨ 32 * p ∣ r - 1) →
    a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 27 * (47 + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (a + 1) * (3 ^ 5 * 257 * 37 * 31 * 47) * (∏ r ∈ R, r) →
    (∀ r ∈ R, ¬ 5 ∣ r + 1 ∧ ¬ 19 ∣ r + 1 ∧ ¬ 257 ∣ r + 1) →
    (∑ r ∈ R, (r + 1).factorization 3) + (47 + 1 : ℕ).factorization 3 = 5 → a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro a p R hp h53 hshape hdiv h16 hLarge hres hR heq hnonneg hsum
  rcases hshape with hlin | hsquare
  · exact (hA1 a p R hp h53 hlin hdiv h16 hLarge hres hR heq hnonneg hsum).trans
      (Nat.le_max_left A1 A2)
  · exact (hA2 a p R hp h53 hsquare hdiv h16 hLarge hres hR heq hnonneg hsum).trans
      (Nat.le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R2
