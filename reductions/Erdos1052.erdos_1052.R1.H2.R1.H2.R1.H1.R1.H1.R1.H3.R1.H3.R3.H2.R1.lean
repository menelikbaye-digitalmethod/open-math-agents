import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
      31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
      (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
        3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n % 65536 = 16384 →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
      31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
      (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
        3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n % 65536 = 32768 →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
      31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
      (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
        3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n % 65536 = 49152 →
      padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
      31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → 16384 ∣ padicValNat 2 n → S.card ≤ 20 →
      (∃ z ∈ S, ∃ q ∈ S, z < 250050 ∧ ¬ z ∣ 2 ^ padicValNat 2 n + 1 ∧
        3604481 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n % 65536 = 0 →
      padicValNat 2 n ≤ A

lemma mod65536_of_dvd (a : ℕ) (h : 16384 ∣ a) :
    a % 65536 = 16384 ∨ a % 65536 = 32768 ∨ a % 65536 = 49152 ∨ a % 65536 = 0 := by
  have hlt : a % 65536 < 65536 := Nat.mod_lt a (by decide)
  have hd : 16384 ∣ a % 65536 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.mod_mod_of_dvd a (by decide : 16384 ∣ 65536)]
    exact Nat.mod_eq_zero_of_dvd h
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hns S hS hsize hupper h4d h3n h5 h7 h19 hres h16 h32 h31
    hlow h223 h991 h1783 h48 hthick htwo high hc hkernel
  have hA1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hA2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hA3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hA4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases mod65536_of_dvd (padicValNat 2 n) high with hcong | hcong | hcong | hcong
  · exact (h1 n hn hns S hS hsize hupper h4d h3n h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel hcong).trans hA1
  · exact (h2 n hn hns S hS hsize hupper h4d h3n h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel hcong).trans hA2
  · exact (h3 n hn hns S hS hsize hupper h4d h3n h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel hcong).trans hA3
  · exact (h4 n hn hns S hS hsize hupper h4d h3n h5 h7 h19 hres h16 h32 h31
      hlow h223 h991 h1783 h48 hthick htwo high hc hkernel hcong).trans hA4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1
