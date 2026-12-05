import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- a % 32 = 16 leaves four residues modulo 128: 16, 48, 80 and 112.
-- They are the four classes of the odd cofactor a/16 modulo 8.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2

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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ q : ℕ, q.Prime ∧ 1899 ≤ q ∧ q ≠ 65537 ∧ q ∣ n ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 256 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1 ∧ (15361 ≤ q ∨ q ^ 2 ∣ n)) →
    padicValNat 2 n % 128 = 16 →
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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ q : ℕ, q.Prime ∧ 1899 ≤ q ∧ q ≠ 65537 ∧ q ∣ n ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 256 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1 ∧ (15361 ≤ q ∨ q ^ 2 ∣ n)) →
    padicValNat 2 n % 128 = 48 →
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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ q : ℕ, q.Prime ∧ 1899 ≤ q ∧ q ≠ 65537 ∧ q ∣ n ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 256 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1 ∧ (15361 ≤ q ∨ q ^ 2 ∣ n)) →
    padicValNat 2 n % 128 = 80 →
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
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ q : ℕ, q.Prime ∧ 1899 ≤ q ∧ q ≠ 65537 ∧ q ∣ n ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 256 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1 ∧ (15361 ≤ q ∨ q ^ 2 ∣ n)) →
    padicValNat 2 n % 128 = 112 →
    padicValNat 2 n ≤ A

lemma mod_four (k : ℕ) : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  omega

lemma residue128 (a : ℕ) (ha : a % 32 = 16) :
    a % 128 = 16 ∨ a % 128 = 48 ∨ a % 128 = 80 ∨ a % 128 = 112 := by
  have hdiv : 32 * (a / 32) + a % 32 = a := Nat.div_add_mod a 32
  rw [ha] at hdiv
  set k : ℕ := a / 32
  have hmul : (32 * k) % 128 = 32 * (k % 4) := Nat.mul_mod_mul_left 32 k 4
  have hres : a % 128 = 32 * (k % 4) + 16 := by
    rw [← hdiv]
    have hadd : (32 * k + 16) % 128 = ((32 * k) % 128 + 16 % 128) % 128 :=
      Nat.add_mod (32 * k) 16 128
    rw [hadd, hmul, show (16 : ℕ) % 128 = 16 by decide]
    have hle : k % 4 ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide))
    have hbound : 32 * (k % 4) + 16 ≤ 112 := by
      calc
        32 * (k % 4) + 16 ≤ 32 * 3 + 16 := Nat.add_le_add_right (Nat.mul_le_mul_left 32 hle) 16
        _ = 112 := by decide
    have hsmall : 32 * (k % 4) + 16 < 128 := lt_of_le_of_lt hbound (by decide)
    exact Nat.mod_eq_of_lt hsmall
  rcases mod_four k with hk | hk | hk | hk
  · left; rw [hres, hk]
  · right; left; rw [hres, hk]
  · right; right; left; rw [hres, hk]
  · right; right; right; rw [hres, hk]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3h⟩ ⟨A4, h4h⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hns S hS hsize hX h4 h3n h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF h128 hq
  have hA1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hA2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hA3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hA4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases residue128 (padicValNat 2 n) ha with hcong | hcong | hcong | hcong
  · exact (h1 n hn hns S hS hsize hX h4 h3n h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF h128 hq hcong).trans hA1
  · exact (h2 n hn hns S hS hsize hX h4 h3n h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF h128 hq hcong).trans hA2
  · exact (h3h n hn hns S hS hsize hX h4 h3n h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF h128 hq hcong).trans hA3
  · exact (h4h n hn hns S hS hsize hX h4 h3n h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF h128 hq hcong).trans hA4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2
