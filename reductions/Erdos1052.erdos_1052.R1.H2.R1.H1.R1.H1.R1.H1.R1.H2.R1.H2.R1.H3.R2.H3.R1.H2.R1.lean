import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
      padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → ¬ 103 ∣ n →
      padicValNat 2 n % 64 = 8 →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
      padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → ¬ 103 ∣ n →
      padicValNat 2 n % 64 = 24 →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
      padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → ¬ 103 ∣ n →
      padicValNat 2 n % 64 = 40 →
      padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
      padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → ¬ 103 ∣ n →
      padicValNat 2 n % 64 = 56 →
      padicValNat 2 n ≤ A

lemma mod64_of_mod16 (a : ℕ) (h : a % 16 = 8) :
    a % 64 = 8 ∨ a % 64 = 24 ∨ a % 64 = 40 ∨ a % 64 = 56 := by
  have hlt : a % 64 < 64 := Nat.mod_lt a (by decide)
  have hr : (a % 64) % 16 = 8 := by
    rw [Nat.mod_mod_of_dvd a (by decide : 16 ∣ 64), h]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hS he hcls c47 c61 c103
  have hA1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hA2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hA3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hA4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases mod64_of_mod16 (padicValNat 2 n) hcls with hcong | hcong | hcong | hcong
  · exact (h1 n hn hS he hcls c47 c61 c103 hcong).trans hA1
  · exact (h2 n hn hS he hcls c47 c61 c103 hcong).trans hA2
  · exact (h3 n hn hS he hcls c47 c61 c103 hcong).trans hA3
  · exact (h4 n hn hS he hcls c47 c61 c103 hcong).trans hA4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1
